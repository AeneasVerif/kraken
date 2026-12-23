/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeSpecs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTcAdapters
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeStOps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` App/Positivity/RecArg Checkers (`21..23/32`)
(`SingleFile/UnivV2SimpleIndSafePos`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**) memory-safety verification for:
- `lk_v2_ind_is_valid_app` (`21/32`);
- `lk_v2_ind_check_positivity` (`22/32`, bounded `steps < 256`, restores `lctx`, `0` leaks!);
- `lk_v2_ind_is_rec_arg` (`23/32`, bounded `steps < 256`, restores `lctx`, `0` leaks!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafePos

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv
open TypeChecker.EngineWpState TypeChecker.EngineWpFullCic
open Kernel SimpleInductV2 Wp FullWpL1Env FullWpL1Env2 FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSafePos leaked arch imports: {arch.toList}"

public section

/-! ## 1. Reusable `LiveExprIn` Tag / Field Extractors -/

theorem v2_pos_expr_info {rt p : BitVec 64} {H : LkHeapMap} {e : LkExpr}
    (he : LiveExprIn H p e) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (tag : Nat), tag ≤ 11 ∧
      (∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (BitVec.ofNat 32 tag, ()) m →
        lkObjTagSpec (p, ()) m Q X) ∧
      (tag = 5 → ∃ fP aP fE aE, LiveExprIn H fP fE ∧ LiveExprIn H aP aE ∧
        TwoZoneEdge H LkPersistMap.empty p fP ∧ TwoZoneEdge H LkPersistMap.empty p aP ∧
        (∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (fP, ()) m → lkCtorGetSpec (p, 0#32, ()) m Q X) ∧
        (∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (aP, ()) m → lkCtorGetSpec (p, 1#32, ()) m Q X)) ∧
      (tag = 7 → ∃ un dom body bi uP dP bP, e = .forallE un dom body bi ∧
        LiveNameIn H uP un ∧ LiveExprIn H dP dom ∧ LiveExprIn H bP body ∧
        TwoZoneEdge H LkPersistMap.empty p uP ∧ TwoZoneEdge H LkPersistMap.empty p dP ∧
        TwoZoneEdge H LkPersistMap.empty p bP ∧
        (∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (dP, ()) m → lkCtorGetSpec (p, 1#32, ()) m Q X) ∧
        (∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (bP, ()) m → lkCtorGetSpec (p, 2#32, ()) m Q X)) := by
  have hOfCtor : ∀ {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      t ≤ 11 → objs.length ≤ 4 → LkTwoZoneCtor H LkPersistMap.empty p t objs sc →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      (∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (BitVec.ofNat 32 t, ()) m →
        lkObjTagSpec (p, ()) m Q X) ∧
      (∀ k (hk : k < objs.length) m, LkLiveHeapInv rt H m → ∀ Q X,
        Q (objs[k]'hk, ()) m → lkCtorGetSpec (p, BitVec.ofNat 32 k, ()) m Q X) := by
    intro t objs sc ht11 hlen4 ⟨h0, hns, hobj⟩
    rcases hobj with ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩
    · refine ⟨h0, hns, ?_, ?_⟩
      · intro m hinv Q X hq
        obtain ⟨F, hm⟩ := lkLiveHeapInv_obj_sep hinv ho
        dsimp only [LkHeapObj.atPtr] at hm
        dsimp only [lkObjTagSpec]
        rw [ite_eq_right (by simp [hns])]
        refine ⟨o.hdr, _, by fperm hm, ?_⟩
        have hEq : o.hdr.tag.setWidth 32 = BitVec.ofNat 32 t :=
          BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_setWidth, ht])
        rwa [hEq]
      · intro k hk m hinv Q X hq
        obtain ⟨F, hm⟩ := lkLiveHeapInv_obj_sep hinv ho
        dsimp only [LkHeapObj.atPtr] at hm
        rw [hpay] at hm; simp only [LkObjPayload.atPtr] at hm
        have hsp := array64_split_idx (a := p + 8#64) (xs := objs) (i := k) hk (by omega)
          (by fperm hm)
        obtain ⟨mC, mR, hu, hd, hmC, _⟩ := sep_iff.mp hsp
        have hOff : p + 8#64 + (BitVec.setWidth 64 (BitVec.ofNat 32 k) <<< 3) =
            p + 8#64 + BitVec.ofNat 64 k * 8#64 := by
          congr 1; apply BitVec.eq_of_toNat_eq
          have hkLt : k < 2 ^ 32 := by omega
          simp [BitVec.toNat_setWidth, BitVec.toNat_mul, Nat.mod_eq_of_lt hkLt,
            Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : k * 8 < 2 ^ 64)]
          omega
        exact ⟨objs[k]'hk, Eq mR, sep_iff.mpr ⟨mC, mR, hu, hd, by rw [hOff]; exact hmC, rfl⟩, hq⟩
    · cases hp
  cases e with
  | bvar _ =>
    rcases he with ⟨_, hc, _⟩; obtain ⟨h0, hns, htag, _⟩ := hOfCtor (by decide) (by simp) hc
    exact ⟨h0, hns, 0, by decide, htag, (fun h => by cases h), (fun h => by cases h)⟩
  | fvar _ =>
    rcases he with ⟨_, hc, _⟩; obtain ⟨h0, hns, htag, _⟩ := hOfCtor (by decide) (by simp) hc
    exact ⟨h0, hns, 1, by decide, htag, (fun h => by cases h), (fun h => by cases h)⟩
  | mvar _ =>
    rcases he with ⟨_, hc, _⟩; obtain ⟨h0, hns, htag, _⟩ := hOfCtor (by decide) (by simp) hc
    exact ⟨h0, hns, 2, by decide, htag, (fun h => by cases h), (fun h => by cases h)⟩
  | sort _ =>
    rcases he with ⟨_, hc, _⟩; obtain ⟨h0, hns, htag, _⟩ := hOfCtor (by decide) (by simp) hc
    exact ⟨h0, hns, 3, by decide, htag, (fun h => by cases h), (fun h => by cases h)⟩
  | const _ _ =>
    rcases he with ⟨_, _, hc, _⟩; obtain ⟨h0, hns, htag, _⟩ := hOfCtor (by decide) (by simp) hc
    exact ⟨h0, hns, 4, by decide, htag, (fun h => by cases h), (fun h => by cases h)⟩
  | app fE aE =>
    rcases he with ⟨fP, aP, hc, hf, ha⟩
    obtain ⟨h0, hns, htag, hget⟩ := hOfCtor (by decide) (by simp) hc
    exact ⟨h0, hns, 5, by decide, htag,
      (fun _ => ⟨fP, aP, fE, aE, hf, ha,
        Or.inl ⟨5, [fP, aP], _, hc, by simp⟩, Or.inl ⟨5, [fP, aP], _, hc, by simp⟩,
        fun m hinv Q X hq => hget 0 (by simp) m hinv Q X hq,
        fun m hinv Q X hq => hget 1 (by simp) m hinv Q X hq⟩),
      (fun h => by cases h)⟩
  | lam _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; obtain ⟨h0, hns, htag, _⟩ := hOfCtor (by decide) (by simp) hc
    exact ⟨h0, hns, 6, by decide, htag, (fun h => by cases h), (fun h => by cases h)⟩
  | forallE un dom body bi =>
    rcases he with ⟨uP, dP, bP, hc, hu, hd, hb⟩
    obtain ⟨h0, hns, htag, hget⟩ := hOfCtor (by decide) (by simp) hc
    exact ⟨h0, hns, 7, by decide, htag, (fun h => by cases h),
      (fun _ => ⟨un, dom, body, bi, uP, dP, bP, rfl, hu, hd, hb,
        Or.inl ⟨7, [uP, dP, bP], _, hc, by simp⟩, Or.inl ⟨7, [uP, dP, bP], _, hc, by simp⟩,
        Or.inl ⟨7, [uP, dP, bP], _, hc, by simp⟩,
        fun m hinv Q X hq => hget 1 (by simp) m hinv Q X hq,
        fun m hinv Q X hq => hget 2 (by simp) m hinv Q X hq⟩)⟩
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; obtain ⟨h0, hns, htag, _⟩ := hOfCtor (by decide) (by
      simp) hc
    exact ⟨h0, hns, 8, by decide, htag, (fun h => by cases h), (fun h => by cases h)⟩
  | lit _ =>
    rcases he with ⟨_, hc, _⟩; obtain ⟨h0, hns, htag, _⟩ := hOfCtor (by decide) (by simp) hc
    exact ⟨h0, hns, 9, by decide, htag, (fun h => by cases h), (fun h => by cases h)⟩
  | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; obtain ⟨h0, hns, htag, _⟩ := hOfCtor (by decide) (by simp) hc
    exact ⟨h0, hns, 10, by decide, htag, (fun h => by cases h), (fun h => by cases h)⟩
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; obtain ⟨h0, hns, htag, _⟩ := hOfCtor (by decide) (by simp) hc
    exact ⟨h0, hns, 11, by decide, htag, (fun h => by cases h), (fun h => by cases h)⟩

/-! ## 2. `lk_v2_ind_is_valid_app` (`21/32`) -/

/-- Exact WP spec of `lk_v2_ind_is_valid_app(st, t, out_idxs)`: read-only on `H` and `ext` (`0`
leaks!), returns `0#32`, `1#32`, or `2#32`, and when `res = 1#32` and `outIdxs ≠ 0#64`, writes
live reachable index expressions into `outIdxs[0..nindices)`! -/
@[expose] def lkV2IndIsValidAppSpec : Spec [i64, i64, i64] [i32] :=
  fun (st, t, outIdxs, ()) m Q _ =>
    ∃ (rt pool nparams indName indConst nindices : BitVec 64)
      (params tmpArgs outInit : List (BitVec 64))
      (H : LkHeapMap) (ext : AllocMap) (R : Bag)
      (tE indConstE : LkExpr) (indNm : LkName) (F : Mem 64 → Prop),
      let outMem := if outIdxs = 0#64 then emp else array64 outIdxs outInit
      nparams.toNat ≤ 16 ∧ nindices.toNat ≤ 16 ∧ params.length = 16 ∧ tmpArgs.length = 32 ∧
      (outIdxs ≠ 0#64 → nindices.toNat ≤ outInit.length ∧ outInit.length * 8 < 2 ^ 64) ∧
      v2HeapInv H R ∧
      LiveExprIn H t tE ∧ HeapReach H (rcSupp R) t ∧
      LiveExprIn H indConst indConstE ∧ HeapReach H (rcSupp R) indConst ∧
      LiveNameIn H indName indNm ∧ HeapReach H (rcSupp R) indName ∧
      (∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
        ∃ pe, LiveExprIn H (params[k]'hkl) pe ∧ HeapReach H (rcSupp R) (params[k]'hkl)) ∧
      LkExtFramed ext (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
        cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
        cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
        array64 (st + 2096#64) tmpArgs ⋆ outMem ⋆ F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
       cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
       cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
       array64 (st + 2096#64) tmpArgs ⋆ outMem ⋆ F) m ∧
      ∀ (res : BitVec 32) (tmpArgs' out' : List (BitVec 64)) (m' : Mem 64),
        (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) →
        tmpArgs'.length = 32 → out'.length = outInit.length →
        (res = 1#32 → outIdxs ≠ 0#64 → ∀ k (_hk : k < nindices.toNat) (hkl : k < out'.length),
          ∃ ie, LiveExprIn H (out'[k]'hkl) ie ∧ HeapReach H (rcSupp R) (out'[k]'hkl)) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
         cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
         cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
         array64 (st + 2096#64) tmpArgs' ⋆
         (if outIdxs = 0#64 then emp else array64 outIdxs out') ⋆ F) m' →
        Q (res, ()) m'

private theorem v2_is_valid_app_loop4_wp {Γ : Env}
    {st outIdxs rt pool nparams indName indConst nindices i0 : BitVec 64}
    {params ta2 outInit : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {indNm : LkName} {F : Mem 64 → Prop} {m4 : Mem 64} {Q : Post [i32]}
    (hOcc : Γ.Has "lk_v2_ind_has_occ" lkV2IndHasOccSpec)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hta2L : ta2.length = 32) (hiEq : i0.toNat = nparams.toNat)
    (hOutOk : outIdxs ≠ 0#64 → nindices.toNat ≤ outInit.length ∧ outInit.length * 8 < 2 ^ 64)
    (hInv : v2HeapInv H R) (hnm : LiveNameIn H indName indNm) (hnmR : HeapReach H (rcSupp R)
      indName)
    (hta2Live : ∀ k (_hk : k < (nparams + nindices).toNat) (hkl : k < ta2.length),
      ∃ ae, LiveExprIn H (ta2[k]'hkl) ae ∧ HeapReach H (rcSupp R) (ta2[k]'hkl))
    (hFrUpd : ∀ out' : List (BitVec 64), out'.length = outInit.length →
      LkExtFramed ext (array64 (st + 2096#64) ta2 ⋆
        (if outIdxs = 0#64 then emp else array64 outIdxs out') ⋆
        cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
        cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
        cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆ F))
    (hm4 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 (st + 2096#64) ta2 ⋆
      (if outIdxs = 0#64 then emp else array64 outIdxs outInit) ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
      cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
      cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆ F) m4)
    (hQ : ∀ (res : BitVec 32) (out' : List (BitVec 64)) (m' : Mem 64),
      (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) → out'.length = outInit.length →
      (res = 1#32 → outIdxs ≠ 0#64 → ∀ k (_hk : k < nindices.toNat) (hkl : k < out'.length),
        ∃ ie, LiveExprIn H (out'[k]'hkl) ie ∧ HeapReach H (rcSupp R) (out'[k]'hkl)) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
       cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
       cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
       array64 (st + 2096#64) ta2 ⋆
       (if outIdxs = 0#64 then emp else array64 outIdxs out') ⋆ F) m' → Q (res, ()) m') :
    wp Γ Q (fun _ _ _ _ => False)
      (Expr.group
        (fun Js => Blocks.cons (fun (p : Tup Val [i64]) =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
              args := (Arg.var p.fst, Arg.var (nparams + nindices), PUnit.unit) } fun c =>
            Expr.jnz (Arg.var c.fst)
              (Expr.load i64 (Arg.var st) fun lrt =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var st, Arg.imm 8, PUnit.unit) } fun pp =>
                Expr.load i64 (Arg.var pp.fst) fun lpool =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var st, Arg.imm 64, PUnit.unit) } fun pnm =>
                Expr.load i64 (Arg.var pnm.fst) fun lnm =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var st, Arg.imm 2096, PUnit.unit) } fun pta =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 8, PUnit.unit) } fun off =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var pta.fst, Arg.var off.fst, PUnit.unit) } fun pe =>
                Expr.load i64 (Arg.var pe.fst) fun le =>
                Expr.call (as := [i64, i64, i64, i64]) (bs := [i32]) "lk_v2_ind_has_occ"
                  (Arg.var lrt, Arg.var lpool, Arg.var lnm, Arg.var le, PUnit.unit) fun ho =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                    args := (Arg.var ho.fst, Arg.imm 2, PUnit.unit) } fun c2 =>
                Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.imm 2, PUnit.unit))
                  (Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                      args := (Arg.var ho.fst, Arg.imm 0, PUnit.unit) } fun c0 =>
                  Expr.jnz (Arg.var c0.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
                    (Expr.group
                      (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var p.fst, Arg.imm 1, PUnit.unit) } fun j1 =>
                        Expr.jump Js.fst (Arg.var j1.fst, PUnit.unit)) Blocks.nil)
                      fun Js2 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                            args := (Arg.var outIdxs, Arg.imm 0, PUnit.unit) } fun co =>
                        Expr.jnz (Arg.var co.fst)
                          (Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var st, Arg.imm 48, PUnit.unit) } fun pnp =>
                          Expr.load i64 (Arg.var pnp.fst) fun lnp =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.sub i64,
                              args := (Arg.var p.fst, Arg.var lnp, PUnit.unit) } fun sub =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var sub.fst, Arg.imm 8, PUnit.unit) } fun ooff =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var outIdxs, Arg.var ooff.fst, PUnit.unit) } fun po =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var st, Arg.imm 2096, PUnit.unit) } fun pta2 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p.fst, Arg.imm 8, PUnit.unit) } fun off2 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var pta2.fst, Arg.var off2.fst, PUnit.unit) } fun pe2 =>
                          Expr.load i64 (Arg.var pe2.fst) fun le2 =>
                          Expr.store (Arg.var le2) (Arg.var po.fst) (Expr.jump Js2.fst PUnit.unit))
                          (Expr.jump Js2.fst PUnit.unit))))
              (Expr.ret (Arg.imm 1, PUnit.unit))) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.var i0, PUnit.unit)) m4 := by
  let F_base := cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
    cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆ F
  have hNeedNat : (nparams + nindices).toNat = nparams.toNat + nindices.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  let inv4 : (BitVec 64 × List (BitVec 64)) → Mem 64 → Prop := fun ⟨j, outJ⟩ m =>
    nparams.toNat ≤ j.toNat ∧ j.toNat ≤ (nparams + nindices).toNat ∧
    outJ.length = outInit.length ∧
    (outIdxs ≠ 0#64 → ∀ k (_hk : k < j.toNat - nparams.toNat) (hkl : k < outJ.length),
      ∃ ie, LiveExprIn H (outJ[k]'hkl) ie ∧ HeapReach H (rcSupp R) (outJ[k]'hkl)) ∧
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 (st + 2096#64) ta2 ⋆
     (if outIdxs = 0#64 then emp else array64 outIdxs outJ) ⋆ F_base) m
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List (BitVec 64))
    (fun s => (s.1, ())) (fun s => (nparams + nindices).toNat - s.1.toNat)
    (fun _ => True) inv4 emp
    (fun _L4 hL4 => by
      sym =>
        fsteps
        ftactic =>
          exact hL4 (i0, outInit) m4 trivial (by
            rw [sep_emp]; exact ⟨by omega, by omega, rfl, fun _ _ hk => by omega,
              by dsimp only [F_base]; fperm hm4⟩))
    fun _L4 ⟨j, outJ⟩ m5 _ hm5 ih4 => ?_
  rw [sep_emp] at hm5; rcases hm5 with ⟨hjGe, hjLe, houtL, houtLive, hm5⟩
  dsimp only [Blocks.get]
  by_cases hjLt : j.toNat < (nparams + nindices).toNat
  · have hultJ : j.ult (nparams + nindices) = true := by simpa [BitVec.ult] using hjLt
    have hJDiv : (j * 8#64).toNat / 8 = j.toNat := by
      rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hm5_occ : (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 64#64) indName ⋆
        array64 (st + 2096#64) ta2 ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 (st + 48#64) nparams ⋆
         cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
         array64 (st + 272#64) params ⋆
         (if outIdxs = 0#64 then emp else array64 outIdxs outJ) ⋆ F)) m5 := by
      dsimp only [F_base] at hm5; fperm hm5
    have hm5_box : Unit → _ := fun () => hm5; clear hm5
    sym =>
      fsteps
      ftactic =>
        clear hm5_occ
        have hm5 := hm5_box ()
        obtain ⟨ae, haeL, haeR⟩ := hta2Live j.toNat hjLt (by omega)
        have hGetJ : ta2[(j * 8#64).toNat / 8]'(by omega) = ta2[j.toNat]'(by omega) := by congr 1
        apply wp_call_of_spec; apply hOcc; dsimp only [vals, Arg.val]
        rw [hGetJ]
        refine ⟨H, ext, R, indNm, ae,
          array64 (st + 2096#64) ta2 ⋆
          (if outIdxs = 0#64 then emp else array64 outIdxs outJ) ⋆ F_base,
          hInv,
          fun q c hq mx hmx => hFrUpd outJ houtL q c hq mx (by
            dsimp only [F_base] at hmx; fperm hmx),
          hnm, hnmR, haeL, haeR, by fperm hm5, fun ho m6 _ hm6 => ?_⟩
        by_cases hHo2 : ho = 2#32
        · subst hHo2
          sym =>
            fsteps
            ftactic =>
              exact hQ 2#32 outJ m6 (Or.inr (Or.inr rfl)) houtL
                (fun h => absurd h (by decide)) (by dsimp only [F_base] at hm6; fperm hm6)
        · by_cases hHo0 : ho = 0#32
          · subst hHo0
            by_cases hOut0 : outIdxs = 0#64
            · subst hOut0
              sym =>
                fsteps
                ftactic =>
                  exact ih4 (j + 1#64, outJ) m6 (by dsimp only; rw [hj1]; omega) trivial
                    (by rw [sep_emp]; exact ⟨by rw [hj1]; omega, by rw [hj1]; omega, houtL,
                      fun h => absurd rfl h, by fperm hm6⟩)
            · have ⟨hniOut, _⟩ := hOutOk hOut0
              have hSubNat : (j - nparams).toNat = j.toNat - nparams.toNat := by
                rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
              have hSubDiv : ((j - nparams) * 8#64).toNat / 8 = j.toNat - nparams.toNat := by
                rw [BitVec.toNat_mul, hSubNat, show (8#64 : BitVec 64).toNat = 8 from rfl,
                  Nat.mod_eq_of_lt (by omega)]; omega
              have hm6_st : (cell64 (st + 48#64) nparams ⋆ array64 (st + 2096#64) ta2 ⋆
                  array64 outIdxs outJ ⋆
                  (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
                   cell64 (st + 8#64) pool ⋆ cell64 (st + 64#64) indName ⋆
                   cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
                   array64 (st + 272#64) params ⋆ F)) m6 := by
                simp only [hOut0, ↓reduceIte] at hm6; dsimp only [F_base] at hm6; fperm hm6
              clear hm6
              sym =>
                fsteps
                ftactic =>
                  rename_i m7 pkO hpkO _ hm7
                  rw [hSubDiv, hGetJ] at hpkO; subst hpkO
                  exact ih4 (j + 1#64, outJ.set (j.toNat - nparams.toNat) (ta2[j.toNat]'(by omega)))
                    m7
                    (by dsimp only; rw [hj1]; omega) trivial
                    (by rw [sep_emp]; refine ⟨by rw [hj1]; omega, by rw [hj1]; omega, by
                      simp [houtL],
                      fun _ k hk hkl => ?_,
                      by simp only [hOut0, ↓reduceIte]; dsimp only [F_base]; fperm hm7⟩
                        by_cases hkj : k = j.toNat - nparams.toNat
                        · subst hkj; simp only [List.getElem_set_self]; exact ⟨ae, haeL, haeR⟩
                        · rw [List.getElem_set_ne (Ne.symm hkj)]
                          exact houtLive hOut0 k (by rw [hj1] at hk; omega) (by simp at hkl; omega))
          · sym =>
              fsteps
              ftactic =>
                exact hQ 0#32 outJ m6 (Or.inl rfl) houtL
                  (fun h => absurd h (by decide)) (by dsimp only [F_base] at hm6; fperm hm6)
  · have hjEq : j.toNat = (nparams + nindices).toNat := by omega
    have hultJ : j.ult (nparams + nindices) = false := by simp [BitVec.ult]; omega
    sym =>
      fsteps
      ftactic =>
        exact hQ 1#32 outJ m5 (Or.inr (Or.inl rfl)) houtL
          (fun _ hne k hk hkl => houtLive hne k (by omega) hkl)
          (by dsimp only [F_base] at hm5; fperm hm5)

theorem lk_v2_ind_is_valid_app_wp (Γ : Env)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hEqv : Γ.Has "lk_expr_eqv" v2ExprEqvSpec)
    (hOcc : Γ.Has "lk_v2_ind_has_occ" lkV2IndHasOccSpec) :
    ∀ xs m Q, lkV2IndIsValidAppSpec xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_v2_ind_is_valid_app.body xs m Q (fun _ _ _ _ => False) := by
  dsimp [lk_v2_ind_is_valid_app]; rintro ⟨st, t, outIdxs, ⟨⟩⟩ m0 Q
    ⟨rt, pool, nparams, indName, indConst, nindices, params, tmpArgs0, outInit, H, ext, R,
      tE, indConstE, indNm, F, hnpLe, hniLe, hpL, htaL, hOutOk, hInv, ht, htR, hic, hicR,
      hnm, hnmR, hParLive, hFr0, hm0, hQ⟩
  unfold Func.wp lk_v2_ind_is_valid_app_body
  let outMem := if outIdxs = 0#64 then emp else array64 outIdxs outInit
  let F_base := cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
    cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆ F
  have hNeedNat : (nparams + nindices).toNat = nparams.toNat + nindices.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hFrUpd : ∀ (ta' out' : List (BitVec 64)), ta'.length = 32 → out'.length = outInit.length →
      LkExtFramed ext (array64 (st + 2096#64) ta' ⋆
        (if outIdxs = 0#64 then emp else array64 outIdxs out') ⋆ F_base) := by
    intro ta' out' hta' hout'
    have h1 : LkExtFramed ext (array64 (st + 2096#64) tmpArgs0 ⋆ (outMem ⋆ F_base)) :=
      fun q c hq mx hmx => hFr0 q c hq mx (by dsimp only [F_base, outMem] at hmx ⊢; fperm hmx)
    have h2 := v2_extFramed_array64_len (ys := ta') (by omega) h1
    by_cases ho0 : outIdxs = 0#64
    · simp only [outMem, ho0, ↓reduceIte] at h2 ⊢
      exact fun q c hq mx hmx => h2 q c hq mx (by fperm hmx)
    · simp only [outMem, ho0, ↓reduceIte] at h2 ⊢
      have h3 : LkExtFramed ext (array64 outIdxs outInit ⋆ (array64 (st + 2096#64) ta' ⋆ F_base)) :=
        fun q c hq mx hmx => h2 q c hq mx (by fperm hmx)
      have h4 := v2_extFramed_array64_len (ys := out') (by omega) h3
      exact fun q c hq mx hmx => h4 q c hq mx (by fperm hmx)
  have hmNeed : (cell64 (st + 48#64) nparams ⋆ cell64 (st + 216#64) nindices ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
       cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
       array64 (st + 272#64) params ⋆ array64 (st + 2096#64) tmpArgs0 ⋆ outMem ⋆ F)) m0 := by
    dsimp only [outMem]; fperm hm0
  have hm0_box : Unit → _ := fun () => hm0; clear hm0
  sym =>
    fsteps_nogrp
    ftactic =>
      clear hmNeed
      have hm0 := hm0_box ()
      -- Loop 1: peel `.app` nodes (`cnt ≤ 32`)
      let inv1 : (BitVec 64 × BitVec 64 × LkExpr × List (BitVec 64)) → Mem 64 → Prop :=
        fun ⟨cur, cnt, curE, ta⟩ m =>
          cnt.toNat ≤ 32 ∧ ta.length = 32 ∧
          LiveExprIn H cur curE ∧ HeapReach H (rcSupp R) cur ∧
          (∀ k (_hk : k < cnt.toNat) (hkl : k < ta.length),
            ∃ ae, LiveExprIn H (ta[k]'hkl) ae ∧ HeapReach H (rcSupp R) (ta[k]'hkl)) ∧
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
           array64 (st + 2096#64) ta ⋆ outMem ⋆ F_base) m
      refine wp_while_record (ts := [i64, i64])
        (α := BitVec 64 × BitVec 64 × LkExpr × List (BitVec 64))
        (fun s => (s.1, s.2.1, ())) (fun s => 32 - s.2.1.toNat) (fun _ => True) inv1 emp
        (fun _L hL => by
          sym =>
            fsteps
            ftactic =>
              exact hL (t, 0#64, tE, tmpArgs0) m0 trivial (by
                rw [sep_emp]; exact ⟨by decide, htaL, ht, htR, fun _ hk => by simp at hk,
                  by dsimp only [F_base, outMem]; fperm hm0⟩))
        fun _L ⟨cur, cnt, curE, ta⟩ m1 _ hm1 ih1 => ?_
      rw [sep_emp] at hm1
      rcases hm1 with ⟨hcntLe, htaLen, hcurL, hcurR, htaLive, hm1⟩
      dsimp only [Blocks.get]
      have hLh1 : LkLiveHeapInv rt H m1 :=
        lkTwoZoneExt_to_liveHeapInv (by fperm hm1 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          _) m1)
          hInv.1.2.2.2.2.2.1
      obtain ⟨_, hnsCur, tag, _, hTagSpec, hApp5, _⟩ := v2_pos_expr_info (rt := rt) hcurL
      sym =>
        fsteps
        ftactic =>
          apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
          rw [hnsCur]
          sym =>
            fsteps
            ftactic =>
              apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
              refine hTagSpec m1 hLh1 _ _ ?_
              by_cases hIsApp : tag = 5
              · subst hIsApp
                obtain ⟨fP, aP, fE, aE, hfL, haL, hedF, hedA, hGetF, hGetA⟩ := hApp5 rfl
                by_cases hFull : 32 ≤ cnt.toNat
                · have hge : cnt.ult 32#64 = false := by simp [BitVec.ult]; omega
                  sym =>
                    fsteps
                    ftactic =>
                      exact hQ 0#32 ta outInit m1 (Or.inl rfl) htaLen rfl
                        (fun h => absurd h (by decide)) (by
                          dsimp only [F_base, outMem] at hm1; fperm hm1)
                · have hlt32 : cnt.toNat < 32 := by omega
                  have hult32 : cnt.ult 32#64 = true := by simpa [BitVec.ult] using hlt32
                  have hIdxDiv : (cnt * 8#64).toNat / 8 = cnt.toNat := by
                    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                      Nat.mod_eq_of_lt (by omega)]; omega
                  have hcnt1 : (cnt + 1#64).toNat = cnt.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  sym =>
                    fsteps
                    ftactic =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                      refine hGetA m1 hLh1 _ _ ?_
                      have hmTa : (array64 (st + 2096#64) ta ⋆
                          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ outMem ⋆ F_base)) m1 := by
                        fperm hm1
                      clear hm1
                      sym =>
                        fsteps
                        ftactic =>
                          rename_i m2 pk hpk _ hm2
                          rw [hIdxDiv] at hpk; subst hpk
                          have hLh2 : LkLiveHeapInv rt H m2 :=
                            lkTwoZoneExt_to_liveHeapInv (by fperm hm2 :
                              (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m2)
                              hInv.1.2.2.2.2.2.1
                          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                          refine hGetF m2 hLh2 _ _ ?_
                          sym =>
                            fsteps
                            ftactic =>
                              exact ih1 (fP, cnt + 1#64, fE, ta.set cnt.toNat aP) m2
                                (by dsimp only; rw [hcnt1]; omega) trivial
                                (by rw [sep_emp]; refine ⟨by rw [hcnt1]; omega, by simp [htaLen],
                                  hfL, TwoZoneReach.step hcurR hedF, fun k hk hkl => ?_,
                                  by fperm hm2⟩
                                    by_cases hkc : k = cnt.toNat
                                    · subst hkc; simp only [List.getElem_set_self]
                                      exact ⟨aE, haL, TwoZoneReach.step hcurR hedA⟩
                                    · rw [List.getElem_set_ne (Ne.symm hkc)]
                                      exact htaLive k (by rw [hcnt1] at hk; omega) (by
                                        simp at hkl; omega))
              · have hne5 : BitVec.ofNat 32 tag ≠ 5#32 := fun h => hIsApp (by
                  have := congrArg BitVec.toNat h; simp at this; omega)
                by_cases hCntEq : cnt = nparams + nindices
                · subst hCntEq
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      let inv2 : (BitVec 64 × BitVec 64 × List (BitVec 64)) → Mem 64 → Prop :=
                        fun ⟨lo, hi, ta2⟩ m =>
                          lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ (nparams + nindices).toNat ∧
                          ta2.length = 32 ∧
                          (∀ k (_hk : k < (nparams + nindices).toNat) (hkl : k < ta2.length),
                            ∃ ae, LiveExprIn H (ta2[k]'hkl) ae ∧
                              HeapReach H (rcSupp R) (ta2[k]'hkl)) ∧
                          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
                           array64 (st + 2096#64) ta2 ⋆ outMem ⋆ F_base) m
                      refine wp_while_record (ts := [i64, i64])
                        (α := BitVec 64 × BitVec 64 × List (BitVec 64))
                        (fun s => (s.1, s.2.1, ())) (fun s => s.2.1.toNat - s.1.toNat)
                        (fun _ => True) inv2 emp
                        (fun _L2 hL2 => by
                          sym =>
                            fsteps
                            ftactic =>
                              exact hL2 (0#64, nparams + nindices, ta) m1 trivial (by
                                rw [sep_emp]; exact ⟨Nat.zero_le _, Nat.le_refl _, htaLen, htaLive,
                                  hm1⟩))
                        fun _L2 ⟨lo, hi, ta2⟩ m2 _ hm2 ih2 => ?_
                      rw [sep_emp] at hm2
                      rcases hm2 with ⟨hloHi, hhiLe, hta2L, hta2Live, hm2⟩
                      dsimp only [Blocks.get]
                      by_cases hRev : lo.toNat + 1 < hi.toNat
                      · have hlo1 : (lo + 1#64).toNat = lo.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        have hhi1 : (hi - 1#64).toNat = hi.toNat - 1 := by
                          rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp
                        have hultRev : (lo + 1#64).ult hi = true := by
                          simpa [BitVec.ult, hlo1] using hRev
                        have hLoDiv : (lo * 8#64).toNat / 8 = lo.toNat := by
                          rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                            Nat.mod_eq_of_lt (by omega)]; omega
                        have hHiDiv : ((hi - 1#64) * 8#64).toNat / 8 = (hi - 1#64).toNat := by
                          rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                            Nat.mod_eq_of_lt (by omega)]; omega
                        have hm2a : (array64 (st + 2096#64) ta2 ⋆
                            (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ outMem ⋆
                              F_base)) m2 := by
                          fperm hm2
                        clear hm2
                        sym =>
                          fsteps
                          ftactic =>
                            rename_i _ pk1 hpk1 _ _ m3 pk2 hpk2 _ hm3
                            rw [hLoDiv] at hpk1; rw [hHiDiv] at hpk2
                            have hta3L : pk2.length = 32 := by
                              rw [hpk2, List.length_set, hpk1, List.length_set, hta2L]
                            subst hpk2; subst hpk1
                            exact ih2 (lo + 1#64, hi - 1#64,
                              (ta2.set lo.toNat (ta2[((hi - 1#64) *
                                8#64).toNat / 8]'(by omega))).set
                                (hi - 1#64).toNat (ta2[(lo * 8#64).toNat / 8]'(by omega))) m3
                              (by dsimp only; rw [hlo1, hhi1]; omega) trivial
                              (by rw [sep_emp]; refine ⟨by rw [hlo1, hhi1]; omega, by
                                rw [hhi1]; omega,
                                hta3L, fun k hk hkl => ?_, by fperm hm3⟩
                                  by_cases hkh : k = (hi - 1#64).toNat
                                  · subst hkh; simp only [List.getElem_set_self]
                                    have hGetL : ta2[(lo * 8#64).toNat / 8]'(by omega) =
                                      ta2[lo.toNat]'(by omega) := by
                                      congr 1
                                    rw [hGetL]; exact hta2Live lo.toNat (by omega) (by omega)
                                  · rw [List.getElem_set_ne (Ne.symm hkh)]
                                    by_cases hkl0 : k = lo.toNat
                                    · subst hkl0; simp only [List.getElem_set_self]
                                      have hGetH : ta2[((hi - 1#64) * 8#64).toNat / 8]'(by omega) =
                                          ta2[(hi - 1#64).toNat]'(by omega) := by congr 1
                                      rw [hGetH]; exact hta2Live (hi - 1#64).toNat (by omega) (by
                                        omega)
                                    · rw [List.getElem_set_ne (Ne.symm hkl0)]
                                      exact hta2Live k hk (by omega))
                      · have hlo1 : (lo + 1#64).toNat = lo.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        have hultRev : (lo + 1#64).ult hi = false := by
                          simp [BitVec.ult, hlo1]; omega
                        have hmEq : (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
                            cell64 (st + 104#64) indConst ⋆
                            (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
                             cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
                             cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
                             array64 (st + 2096#64) ta2 ⋆ outMem ⋆ F)) m2 := by
                          dsimp only [F_base] at hm2; fperm hm2
                        have hm2_box : Unit → _ := fun () => hm2; clear hm2
                        sym =>
                          fsteps
                          ftactic =>
                            clear hmEq
                            have hm2 := hm2_box ()
                            apply wp_call_of_spec; apply hEqv; dsimp only [vals, Arg.val]
                            refine ⟨H, ext, R, curE, indConstE, array64 (st + 2096#64) ta2 ⋆
                              outMem ⋆ F_base,
                              hInv, hFrUpd ta2 outInit hta2L rfl, hcurL, hcurR, hic, hicR,
                              by fperm hm2, fun heq m3 _ hm3 => ?_⟩
                            by_cases hOom : heq = 2#32
                            · subst hOom
                              sym =>
                                fsteps
                                ftactic =>
                                  exact hQ 2#32 ta2 outInit m3 (Or.inr (Or.inr rfl)) hta2L rfl
                                    (fun h => absurd h (by decide)) (by
                                      dsimp only [F_base, outMem] at hm3; fperm hm3)
                            · by_cases hZ : heq = 0#32
                              · subst hZ
                                sym =>
                                  fsteps
                                  ftactic =>
                                    exact hQ 0#32 ta2 outInit m3 (Or.inl rfl) hta2L rfl
                                      (fun h => absurd h (by decide)) (by
                                        dsimp only [F_base, outMem] at hm3; fperm hm3)
                              · sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    let inv3 : BitVec 64 → Mem 64 → Prop := fun i m =>
                                      i.toNat ≤ nparams.toNat ∧
                                      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
                                       array64 (st + 2096#64) ta2 ⋆ outMem ⋆ F_base) m
                                    refine wp_while_record (ts := [i64]) (α := BitVec 64)
                                      (fun i => (i, ())) (fun i => nparams.toNat - i.toNat)
                                      (fun _ => True) inv3 emp
                                      (fun _L3 hL3 => by
                                        sym =>
                                          fsteps
                                          all_goals (ftactic => first | trivial |
                                            (rw [sep_emp]; exact ⟨Nat.zero_le _, by fperm hm3⟩)))
                                      fun _L3 i m4 _ hm4 ih3 => ?_
                                    rw [sep_emp] at hm4; rcases hm4 with ⟨hiLe, hm4⟩
                                    dsimp only [Blocks.get]
                                    have hm4_np : (cell64 (st + 48#64) nparams ⋆
                                        cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
                                        array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta2 ⋆
                                        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
                                         cell64 (st + 64#64) indName ⋆
                                           cell64 (st + 104#64) indConst ⋆
                                         cell64 (st + 216#64) nindices ⋆ outMem ⋆ F)) m4 := by
                                      dsimp only [F_base] at hm4; fperm hm4
                                    have hm4_box : Unit → _ := fun () => hm4; clear hm4
                                    by_cases hiLt : i.toNat < nparams.toNat
                                    · have hultI : i.ult nparams = true := by
                                        simpa [BitVec.ult] using hiLt
                                      have hIDiv : (i * 8#64).toNat / 8 = i.toNat := by
                                        rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat =
                                          8 from rfl,
                                          Nat.mod_eq_of_lt (by omega)]; omega
                                      have hi1 : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by
                                        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat =
                                          1 from rfl,
                                          Nat.mod_eq_of_lt (by omega)]
                                      sym =>
                                        fsteps
                                        ftactic =>
                                          clear hm4_np
                                          have hm4 := hm4_box ()
                                          obtain ⟨pe, hpeL, hpeR⟩ := hParLive i.toNat hiLt (by
                                            omega)
                                          obtain ⟨ae, haeL, haeR⟩ := hta2Live i.toNat (by omega) (by
                                            omega)
                                          have hGetP : params[(i * 8#64).toNat / 8]'(by omega) =
                                              params[i.toNat]'(by omega) := by congr 1
                                          have hGetA : ta2[(i * 8#64).toNat / 8]'(by omega) =
                                              ta2[i.toNat]'(by omega) := by congr 1
                                          apply wp_call_of_spec; apply hEqv; dsimp only [vals,
                                            Arg.val]
                                          rw [hGetP, hGetA]
                                          refine ⟨H, ext, R, pe, ae, array64 (st + 2096#64) ta2 ⋆
                                            outMem ⋆ F_base,
                                            hInv, hFrUpd ta2 outInit hta2L rfl, hpeL, hpeR, haeL,
                                              haeR,
                                            by fperm hm4, fun peq m5 _ hm5 => ?_⟩
                                          by_cases hP2 : peq = 2#32
                                          · subst hP2
                                            sym =>
                                              fsteps
                                              ftactic =>
                                                exact hQ 2#32 ta2 outInit m5 (Or.inr (Or.inr rfl))
                                                  hta2L rfl
                                                  (fun h => absurd h (by decide))
                                                  (by dsimp only [F_base, outMem] at hm5; fperm hm5)
                                          · by_cases hP0 : peq = 0#32
                                            · subst hP0
                                              sym =>
                                                fsteps
                                                ftactic =>
                                                  exact hQ 0#32 ta2 outInit m5 (Or.inl rfl) hta2L
                                                    rfl
                                                    (fun h => absurd h (by decide))
                                                    (by dsimp only [F_base,
                                                      outMem] at hm5; fperm hm5)
                                            · sym =>
                                                fsteps
                                                all_goals (ftactic =>
                                                  first | (rw [hi1]; omega) | trivial |
                                                  (rw [sep_emp]; exact ⟨by rw [hi1]; omega, by
                                                    fperm hm5⟩))
                                    · have hiEq : i.toNat = nparams.toNat := by omega
                                      have hultI : i.ult nparams = false := by
                                        simp [BitVec.ult]; omega
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          clear hm4_np
                                          have hm4 := hm4_box ()
                                          exact v2_is_valid_app_loop4_wp hOcc hnpLe hniLe hta2L hiEq
                                            hOutOk hInv hnm hnmR hta2Live
                                            (fun out' hout' q c hq mx hmx =>
                                              hFrUpd ta2 out' hta2L hout' q c hq mx (by
                                                dsimp only [F_base]; fperm hmx))
                                            (by dsimp only [F_base, outMem] at hm4; fperm hm4)
                                            fun res out' m' hres hout' hlive' hm' =>
                                              hQ res ta2 out' m' hres hta2L hout' hlive' hm'
                · sym =>
                    fsteps
                    ftactic =>
                      exact hQ 0#32 ta outInit m1 (Or.inl rfl) htaLen rfl
                        (fun h => absurd h (by decide)) (by
                          dsimp only [F_base, outMem] at hm1; fperm hm1)

/-! ## 3. Shared Positivity / RecArg Slice & Lctx-Restore Helpers -/

/-- Extra `LkSimpleIndSt` fields read/written by `check_positivity` and `is_rec_arg` (framed
inside `v2IndTcOuterMem`'s `F` parameter). -/
@[expose] def v2IndPosExtraMem (st pool nparams indName indConst ngPfx ngIdx nindices : BitVec 64)
    (params tmpArgs : List (BitVec 64)) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
  cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
  sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) nindices ⋆
  array64 (st + 272#64) params ⋆ array64 (st + 2096#64) tmpArgs ⋆ F

/-- Shared precondition for `lk_v2_ind_check_positivity` and `lk_v2_ind_is_rec_arg`. -/
@[expose] def v2IndPosPre (st rt pool envRaw stRaw lh ln : BitVec 64) (tmpErr : BitVec 32)
    (nparams indName indConst ngPfx ngIdx nindices : BitVec 64)
    (params tmpArgs : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap)
    (envData : LkDecodeEnvData) (td : LkDecodeTcStateData) (lctxNodes : List (BitVec 64))
    (rest : Bag) (pfxNm indNm : LkName) (indConstE : LkExpr) (F : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  let Rkeep := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))
  st + 192#64 ≠ 0#64 ∧ ngIdx.toNat + 256 ≤ 0xFFFFFFFF ∧
  nparams.toNat ≤ 16 ∧ nindices.toNat ≤ 16 ∧ params.length = 16 ∧ tmpArgs.length = 32 ∧
  LiveNameIn H ngPfx pfxNm ∧ LiveNameIn H indName indNm ∧ HeapReach H (rcSupp Rkeep) indName ∧
  LiveExprIn H indConst indConstE ∧ HeapReach H (rcSupp Rkeep) indConst ∧
  (∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
    ∃ pe, LiveExprIn H (params[k]'hkl) pe ∧ HeapReach H (rcSupp Rkeep) (params[k]'hkl)) ∧
  v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxNodes
    (bagAdd (v2BagOfOptPtr ngPfx) rest)
    (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices params tmpArgs F) m

/-- Shared postcondition for `lk_v2_ind_check_positivity` and `lk_v2_ind_is_rec_arg`: restores
`lh`, `ln`, `lctxNodes` with `0` leaks and advances `ngIdx` by at most `256`! -/
@[expose] def v2IndPosPost (st rt pool envRaw stRaw lh ln : BitVec 64) (tmpErr' : BitVec 32)
    (nparams indName indConst ngPfx ngIdx ngIdx' nindices : BitVec 64)
    (params tmpArgs' : List (BitVec 64)) (H H' : LkHeapMap) (ext ext' : AllocMap)
    (envData : LkDecodeEnvData) (td' : LkDecodeTcStateData) (lctxNodes : List (BitVec 64))
    (rest : Bag) (F : Mem 64 → Prop) (m' : Mem 64) : Prop :=
  let Rkeep := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))
  tmpArgs'.length = 32 ∧ ngIdx'.toNat ≤ ngIdx.toNat + 256 ∧
  LkDecodePreservesReach (H, ext) (H', ext') Rkeep
    (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
      ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr'
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx' nindices params tmpArgs' F)
        mF → q ∈ mF) ∧
  v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr' H' ext' envData td' lctxNodes
    (bagAdd (v2BagOfOptPtr ngPfx) rest)
    (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx' nindices params tmpArgs' F) m'

private theorem v2_pos_outer_mem_upd {st rt pool envRaw stRaw lh1 lh2 ln1 ln2 : BitVec 64}
    {e1 e2 : BitVec 32} {nparams indName indConst ngPfx ng1 ng2 nindices : BitVec 64}
    {params ta1 ta2 : List (BitVec 64)} {F : Mem 64 → Prop} {q : BitVec 64}
    (hta : ta2.length = ta1.length)
    (hq : ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 e1
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1 F) mF →
      q ∈ mF) :
    ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 e2
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2 F) mF →
      q ∈ mF := by
  intro mF hmF
  let A : AllocMap := fun p => if p = q then some 1 else none
  let F_fix := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell64 (st + 184#64) pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) indConst ⋆ cell64 (st + 192#64) ngPfx ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆ F
  have h1 : LkExtFramed A (cell (t := i32) (st + 164#64) e1 ⋆
      (cell64 (st + 168#64) lh1 ⋆ cell64 (st + 176#64) ln1 ⋆
       cell64 (st + 200#64) ng1 ⋆ array64 (st + 2096#64) ta1 ⋆ F_fix)) := by
    intro p _ hp m1 hm1
    have hpq : p = q := Classical.byContradiction fun hne => by simp [A, hne] at hp
    subst hpq
    exact hq m1 (by
      dsimp only [F_fix] at hm1
      unfold v2IndTcOuterMem v2IndPosExtraMem sfLocalCtxMem sfNameGenMem
      simp only [BitVec.add_assoc]; fperm hm1)
  have h1' := v2_extFramed_cell32_upd (v2 := e2) h1
  have h2 : LkExtFramed A (cell64 (st + 168#64) lh1 ⋆
      (cell (t := i32) (st + 164#64) e2 ⋆ cell64 (st + 176#64) ln1 ⋆
       cell64 (st + 200#64) ng1 ⋆ array64 (st + 2096#64) ta1 ⋆ F_fix)) :=
    fun p cp hp m1 hm1 => h1' p cp hp m1 (by fperm hm1)
  have h2' := v2_extFramed_cell64_upd (v2 := lh2) h2
  have h3 : LkExtFramed A (cell64 (st + 176#64) ln1 ⋆
      (cell (t := i32) (st + 164#64) e2 ⋆ cell64 (st + 168#64) lh2 ⋆
       cell64 (st + 200#64) ng1 ⋆ array64 (st + 2096#64) ta1 ⋆ F_fix)) :=
    fun p cp hp m1 hm1 => h2' p cp hp m1 (by fperm hm1)
  have h3' := v2_extFramed_cell64_upd (v2 := ln2) h3
  have h4 : LkExtFramed A (cell64 (st + 200#64) ng1 ⋆
      (cell (t := i32) (st + 164#64) e2 ⋆ cell64 (st + 168#64) lh2 ⋆
       cell64 (st + 176#64) ln2 ⋆ array64 (st + 2096#64) ta1 ⋆ F_fix)) :=
    fun p cp hp m1 hm1 => h3' p cp hp m1 (by fperm hm1)
  have h4' := v2_extFramed_cell64_upd (v2 := ng2) h4
  have h5 : LkExtFramed A (array64 (st + 2096#64) ta1 ⋆
      (cell (t := i32) (st + 164#64) e2 ⋆ cell64 (st + 168#64) lh2 ⋆
       cell64 (st + 176#64) ln2 ⋆ cell64 (st + 200#64) ng2 ⋆ F_fix)) :=
    fun p cp hp m1 hm1 => h4' p cp hp m1 (by fperm hm1)
  have h5' := v2_extFramed_array64_len (ys := ta2) hta.symm h5
  exact h5' q 1 (by simp [A]) mF (by
    dsimp only [F_fix]
    unfold v2IndTcOuterMem v2IndPosExtraMem sfLocalCtxMem sfNameGenMem at hmF
    simp only [BitVec.add_assoc] at hmF; fperm hmF)

theorem v2_pos_split_upd {ext : AllocMap}
    {tcRaw stRaw envRaw st rt pool lh1 lh2 ln1 ln2 : BitVec 64} {e1 e2 : BitVec 32}
    {nparams indName indConst ngPfx ng1 ng2 nindices : BitVec 64}
    {params ta1 ta2 : List (BitVec 64)} {envData : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {F : Mem 64 → Prop} (hta : ta2.length = ta1.length)
    (h : v2ExtFramedSplit ext tcRaw stRaw envRaw envData td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 e1
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1 F))) :
    v2ExtFramedSplit ext tcRaw stRaw envRaw envData td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 e2
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2 F)) := by
  intro q c hq
  rcases h q c hq with h1 | h2 | h3 | h4 | h5 | h6
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (v2_pos_outer_mem_upd hta h6)))))

theorem v2_pos_pres_upd {H0 H1 : LkHeapMap} {ext0 ext1 : AllocMap} {R : Bag}
    {st rt pool envRaw stRaw lh1 lh2 ln1 ln2 : BitVec 64} {e1 e2 : BitVec 32}
    {nparams indName indConst ngPfx ng1 ng2 nindices : BitVec 64}
    {params ta1 ta2 : List (BitVec 64)} {envData : LkDecodeEnvData} {F : Mem 64 → Prop}
    (hta : ta2.length = ta1.length)
    (h : LkDecodePreservesReach (H0, ext0) (H1, ext1) R
      (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
        ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 e1
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1 F)
          mF → q ∈ mF)) :
    LkDecodePreservesReach (H0, ext0) (H1, ext1) R
      (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
        ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 e2
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2 F)
          mF → q ∈ mF) :=
  ⟨⟨h.1.1, fun q sz tk hq hraw =>
    h.1.2 q sz tk (by
      rcases hq with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (v2_pos_outer_mem_upd hta.symm h4)))) hraw⟩, h.2⟩

theorem v2_pos_pres_trans {H0 H1 H2 : LkHeapMap} {ext0 ext1 ext2 : AllocMap} {R : Bag}
    {K : BitVec 64 → Prop}
    (h01 : LkDecodePreservesReach (H0, ext0) (H1, ext1) R K)
    (h12 : LkDecodePreservesReach (H1, ext1) (H2, ext2) R K) :
    LkDecodePreservesReach (H0, ext0) (H2, ext2) R K :=
  ⟨⟨fun p v hp hv => h12.1.1 p v hp (h01.1.1 p v hp hv),
    fun q sz tk hq hraw => h12.1.2 q sz tk hq (h01.1.2 q sz tk hq hraw)⟩,
   lkHeapLeOn_reach_trans h01.2 h12.2⟩

theorem v2_pos_tc_mem_mono {td : LkDecodeTcStateData} {stRaw rt pool envRaw : BitVec 64}
    {HA HB : LkHeapMap} {ext : AllocMap} {m : Mem 64}
    (h : td.mem (HA, ext) stRaw rt pool envRaw m) : td.mem (HB, ext) stRaw rt pool envRaw m := by
  have hMap : ∀ {d : LkDecodeExprMapData} {p : BitVec 64} {mx : Mem 64},
      d.mem (HA, ext) p mx → d.mem (HB, ext) p mx := by
    intro d p mx hmD; unfold LkDecodeExprMapData.mem at hmD ⊢
    by_cases hes : d.es = 0#64
    · rw [ite_eq_left hes] at hmD ⊢; exact hmD
    · rw [ite_eq_right hes] at hmD ⊢
      cases htok : d.tokEs with | none => simp only [htok] at hmD ⊢ | some c =>
        simp only [htok] at hmD ⊢; exact hmD
  have hPset : ∀ {d : LkDecodeExprPsetData} {p : BitVec 64} {mx : Mem 64},
      d.mem (HA, ext) p mx → d.mem (HB, ext) p mx := by
    intro d p mx hmD; unfold LkDecodeExprPsetData.mem at hmD ⊢
    by_cases hes : d.es = 0#64
    · rw [ite_eq_left hes] at hmD ⊢; exact hmD
    · rw [ite_eq_right hes] at hmD ⊢
      cases htok : d.tokEs with | none => simp only [htok] at hmD ⊢ | some c =>
        simp only [htok] at hmD ⊢; exact hmD
  unfold LkDecodeTcStateData.mem at h ⊢
  have h0 := sep_mono (P := td.c0.mem (HA, ext) (stRaw + 40#64)) (P' := td.c0.mem (HB,
    ext) (stRaw + 40#64)) (fun _ => hMap) (by fperm h)
  have h1 := sep_mono (P := td.c1.mem (HA, ext) (stRaw + 64#64)) (P' := td.c1.mem (HB,
    ext) (stRaw + 64#64)) (fun _ => hMap) (by fperm h0)
  have h2 := sep_mono (P := td.c2.mem (HA, ext) (stRaw + 88#64)) (P' := td.c2.mem (HB,
    ext) (stRaw + 88#64)) (fun _ => hMap) (by fperm h1)
  have h3 := sep_mono (P := td.c3.mem (HA, ext) (stRaw + 112#64)) (P' := td.c3.mem (HB,
    ext) (stRaw + 112#64)) (fun _ => hMap) (by fperm h2)
  have h4 := sep_mono (P := td.c4.mem (HA, ext) (stRaw + 136#64)) (P' := td.c4.mem (HB,
    ext) (stRaw + 136#64)) (fun _ => hMap) (by fperm h3)
  have h5 := sep_mono (P := td.s0.mem (HA, ext) (stRaw + 160#64)) (P' := td.s0.mem (HB,
    ext) (stRaw + 160#64)) (fun _ => hPset) (by fperm h4)
  have h6 := sep_mono (P := td.s1.mem (HA, ext) (stRaw + 184#64)) (P' := td.s1.mem (HB,
    ext) (stRaw + 184#64)) (fun _ => hPset) (by fperm h5)
  fperm h6

theorem v2_pos_env_mem_mono {d : LkDecodeEnvData} {envRaw : BitVec 64}
    {HA HB : LkHeapMap} {ext : AllocMap} {m : Mem 64}
    (h : d.mem (HA, ext) envRaw m) : d.mem (HB, ext) envRaw m := by
  unfold LkDecodeEnvData.mem at h ⊢
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at h ⊢; exact h
  · rw [ite_eq_right hes] at h ⊢
    cases htok : d.tokEs with | none => simp only [htok] at h ⊢ | some c =>
      simp only [htok] at h ⊢; exact h

theorem v2_pos_lctx_mono {H H' : LkHeapMap} {P : BitVec 64 → Prop}
    (hle : LkHeapLeOn P H H') (hcl : HeapClosed H P) :
    ∀ {nodes : List (BitVec 64)} {lh : BitVec 64},
      LiveLctxChainMemSafe H nodes lh → (lh = 1#64 ∨ P lh) →
      LiveLctxChainMemSafe H' nodes lh := by
  intro nodes lh hch hP
  induction hch with
  | nil => exact LiveLctxChainMemSafe.nil
  | @cons p dp np rest fid hnot hc hent hrest ih =>
    have hpP : P p := by
      rcases hP with h1 | hp
      · exfalso; subst h1; exact absurd hc.2.1 (by decide)
      · exact hp
    have hdpP : P dp := hcl p dp hpP (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    have hnpP : P np := hcl p np hpP (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    have hc' := lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hpP hc
    have hent' : LiveLctxEntryMemSafe H' dp fid := by
      rcases hent with ⟨ip, fp, up, tp, idxN, unN, tyE, bi, hcd, hi, hf, hu, ht⟩ |
        ⟨ip, fp, up, tp, vp, idxN, unN, tyE, vE, hcd, hi, hf, hu, ht, hv⟩
      · refine Or.inl ⟨ip, fp, up, tp, idxN, unN, tyE, bi,
          lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hdpP hcd,
          liveNatIn_mono_on hle (hcl dp ip hdpP (Or.inl ⟨0, [ip, fp, up, tp], _, hcd, by simp⟩)) hi,
          liveNameIn_mono_on hle hcl (hcl dp fp hdpP (Or.inl ⟨0, [ip, fp, up, tp], _, hcd, by
            simp⟩)) hf,
          liveNameIn_mono_on hle hcl (hcl dp up hdpP (Or.inl ⟨0, [ip, fp, up, tp], _, hcd, by
            simp⟩)) hu,
          liveExprIn_mono_on hle hcl (hcl dp tp hdpP (Or.inl ⟨0, [ip, fp, up, tp], _, hcd, by
            simp⟩)) ht⟩
      · refine Or.inr ⟨ip, fp, up, tp, vp, idxN, unN, tyE, vE,
          lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hdpP hcd,
          liveNatIn_mono_on hle (hcl dp ip hdpP (Or.inl ⟨1, [ip, fp, up, tp, vp], _, hcd, by
            simp⟩)) hi,
          liveNameIn_mono_on hle hcl (hcl dp fp hdpP (Or.inl ⟨1, [ip, fp, up, tp, vp], _, hcd, by
            simp⟩)) hf,
          liveNameIn_mono_on hle hcl (hcl dp up hdpP (Or.inl ⟨1, [ip, fp, up, tp, vp], _, hcd, by
            simp⟩)) hu,
          liveExprIn_mono_on hle hcl (hcl dp tp hdpP (Or.inl ⟨1, [ip, fp, up, tp, vp], _, hcd, by
            simp⟩)) ht,
          liveExprIn_mono_on hle hcl (hcl dp vp hdpP (Or.inl ⟨1, [ip, fp, up, tp, vp], _, hcd, by
            simp⟩)) hv⟩
    exact LiveLctxChainMemSafe.cons hnot hc' hent' (ih (Or.inr hnpP))

theorem v2_pos_envRecArityOk_mono {H H' : LkHeapMap} {ext : AllocMap}
    {envRaw : BitVec 64} {envData : LkDecodeEnvData} {R : Bag}
    (hEnv : sfSafeEnvInv (H, ext) envRaw envData)
    (hAr : v2EnvRecArityOk (H, ext) envData) (hwf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag R))) H H') :
    v2EnvRecArityOk (H', ext) envData := by
  intro s rv hmem hst hci'
  by_cases hes : envData.es = 0#64
  · have h0 := (hEnv.2.1 hes).2.2.2.1; rw [h0] at hmem; cases hmem
  · obtain ⟨_, ci0, _, _, hci0, _⟩ := (hEnv.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 s hmem hst
    have hbagPos : 0 < envData.bag s.cinfo := by
      have hAux : ∀ ss : List LkEnvSlot, s ∈ ss → 0 < bagOfEnvSlots ss s.cinfo := by
        intro ss hms; induction ss with
        | nil => cases hms
        | cons hd tl ih =>
          unfold bagOfEnvSlots
          rcases List.mem_cons.mp hms with rfl | htl
          · rw [ite_eq_left hst]; unfold bagAdd bagSingle; simp only [↓reduceIte]; split <;> omega
          · split
            · unfold bagAdd; have := ih htl; omega
            · exact ih htl
      exact hAux envData.slots hmem
    have hRci : HeapReach H (rcSupp (bagAdd envData.bag R)) s.cinfo :=
      TwoZoneReach.root (by unfold rcSupp bagAdd; omega)
    have hci0' : LiveCInfoIn H' s.cinfo ci0 :=
      liveCInfoIn_mono_on hle v2Step hRci hci0
    rcases hci' with ⟨vp', hciC', hrv'⟩
    cases ci0 with
    | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ =>
      rcases hci0' with ⟨_, hciC0, _⟩
      rcases hciC' with ⟨_, _, ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hp1, _⟩⟩
      · rcases hciC0 with ⟨_, _, ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hp2, _⟩⟩
        · dsimp only at ho1 ho2; rw [ho1] at ho2; injection ho2 with hoEq; subst hoEq; omega
        · cases hp2
      · cases hp1
    | recInfo rv0 =>
      have hAr0 := hAr s rv0 hmem hst hci0
      rcases hci0' with ⟨vp0, hciC0, hrv0⟩
      rcases hciC' with ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩⟩
      · rcases hciC0 with ⟨_, _, ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩⟩
        · dsimp only at ho1 ho2; rw [ho1] at ho2; injection ho2 with hoEq; subst hoEq
          rw [hp1] at hp2; injection hp2 with hobs _; injection hobs with hvp _; subst hvp
          rcases hrv' with ⟨cv1, a1, np1, ni1, nm1, nmin1, r1, hrc1, _, _, hnp1, hni1, hnm1, hnmin1,
            _⟩
          rcases hrv0 with ⟨cv0, a0, np0, ni0, nm0, nmin0, r0, hrc0, _, _, hnp0, hni0, hnm0, hnmin0,
            _⟩
          rcases hrc1 with ⟨_, _, ⟨ov1, hov1, _, _, hpo1⟩ | ⟨_, hpe, _⟩⟩
          · rcases hrc0 with ⟨_, _, ⟨ov0, hov0, _, _, hpo0⟩ | ⟨_, hpe, _⟩⟩
            · dsimp only at hov1 hov0; rw [hov1] at hov0; injection hov0 with hovEq; subst hovEq
              rw [hpo1] at hpo0; injection hpo0 with hobs' _
              injection hobs' with _ h1; injection h1 with _ h2
              injection h2 with hnpEq h3; injection h3 with hniEq h4
              injection h4 with hnmEq h5; injection h5 with hnminEq _
              subst hnpEq; subst hniEq; subst hnmEq; subst hnminEq
              rw [liveNatIn_func hwf' hnp1 hnp0, liveNatIn_func hwf' hni1 hni0,
                liveNatIn_func hwf' hnm1 hnm0, liveNatIn_func hwf' hnmin1 hnmin0]
              exact hAr0
            · cases hpe
          · cases hpe
        · cases hpe
      · cases hpe

/-- Shared epilogue helper for `check_positivity` and `is_rec_arg`: given a post-loop state with
optional `cur`, current `lctx = (lh', ln')` and saved copy `lh`, drops `cur` (if non-zero),
restores `lctx := (lh, ln)`, drops `lh'`, and delivers `v2IndPosPost` with `0` leaks! -/
theorem v2_pos_epilogue_step {Γ : Env}
    {st rt pool envRaw stRaw lh ln lh' ln' cur : BitVec 64} {tmpErr' : BitVec 32}
    {nparams indName indConst ngPfx ngIdx ngIdx' nindices : BitVec 64}
    {params tmpArgs' : List (BitVec 64)} {H0 Hc : LkHeapMap} {ext0 extc : AllocMap}
    {envData : LkDecodeEnvData} {tdc : LkDecodeTcStateData}
    {lctxNodes lctxNodes' : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop}
    {mc : Mem 64} {Q : Post [i32]} {retVal : BitVec 32}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (htaL' : tmpArgs'.length = 32) (hngLe' : ngIdx'.toNat ≤ ngIdx.toNat + 256)
    (hLctx0 : LiveLctxChainMemSafe H0 lctxNodes lh)
    (hPres0c : LkDecodePreservesReach (H0, ext0) (Hc, extc)
      (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
        ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx' nindices params tmpArgs'
            F)
          mF → q ∈ mF))
    (hTcPre : v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' Hc extc envData tdc lctxNodes'
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx' nindices params tmpArgs' F)
        mc)
    (hQ : ∀ (Hf : LkHeapMap) (mf : Mem 64),
      v2IndPosPost st rt pool envRaw stRaw lh ln tmpErr' nparams indName indConst ngPfx ngIdx
        ngIdx' nindices params tmpArgs' H0 Hf ext0 extc envData tdc lctxNodes rest F mf →
      Q (retVal, ()) mf) :
    wp Γ Q (fun _ _ _ _ => False)
      (Expr.group
        (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var st, Arg.imm 168, PUnit.unit) } fun p1 =>
          Expr.load i64 (Arg.var p1.fst) fun oldH =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var st, Arg.imm 168, PUnit.unit) } fun p2 =>
          Expr.store (t := i64) (Arg.var lh) (Arg.var p2.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var st, Arg.imm 176, PUnit.unit) } fun p3 =>
            Expr.store (t := i64) (Arg.var ln) (Arg.var p3.fst)
              (Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                (Arg.var rt, Arg.var oldH, PUnit.unit) fun _ =>
                Expr.ret (Arg.var retVal, PUnit.unit)))) Blocks.nil)
        fun Js =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
              args := (Arg.var cur, Arg.imm 0, PUnit.unit) } fun c =>
          Expr.jnz (Arg.var c.fst)
            (Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
              (Arg.var rt, Arg.var cur, PUnit.unit) fun _ => Expr.jump Js.fst PUnit.unit)
            (Expr.jump Js.fst PUnit.unit)) mc := by
  have ⟨hrtNe, hCtxNe, hLctxNe, hEnvC, hTcC, hArC, hNgC, hLctxC, hInvC, hSplitC, hFrC, hmC⟩ :=
    hTcPre
  let F_ext := v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx' nindices params
    tmpArgs' F
  let Rkeep := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))
  let RafterCur := bagAdd tdc.bag (bagAdd (v2BagOfOptPtr lh') Rkeep)
  -- Step 1: optional `lk_dec(rt, cur)` via `wp_join_group`
  refine wp_join_group (ts := [])
    (fun () m1 => ∃ H1 : LkHeapMap,
      LkHeapLeOn (HeapReach Hc (rcSupp RafterCur)) Hc H1 ∧
      v2HeapInv H1 RafterCur ∧
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty extc ⋆
       v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' tmpErr' Hc extc envData tdc F_ext) m1)
    (fun _J () m1 ⟨H1, hleC1, hInv1, hm1⟩ => by
      -- Step 2: swap `st->lctx := (lh, ln)` and `lk_dec(rt, lh')`!
      have hm1L : (cell64 (st + 168#64) lh' ⋆ cell64 (st + 176#64) ln' ⋆
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty extc ⋆ cell64 st rt ⋆
           cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr' ⋆
           cell64 (st + 184#64) pool ⋆
           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F_ext ⋆
           tdc.mem (Hc, extc) stRaw rt pool envRaw ⋆ envData.mem (Hc, extc) envRaw)) m1 := by
        unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm1
        simp only [BitVec.add_assoc] at hm1; fperm hm1
      clear hm1
      sym =>
        fsteps
        ftactic =>
          rename_i _ _ m2 hm2
          have hSplit2 : v2ExtFramedSplit extc 0#64 stRaw envRaw envData tdc
              (v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr' F_ext) :=
            v2_pos_split_upd rfl hSplitC
          have hFr2 : LkExtFramed extc
              (v2IndTcSliceMem st rt pool envRaw stRaw lh ln tmpErr' Hc extc envData tdc F_ext) :=
            fun q c hq mx hmx => v2ExtFramed_of_split (H := Hc) (rt := rt) (pool := pool)
              hSplit2 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
          have hLh'Ne0 : lh' ≠ 0#64 := by
            cases hLctxC with | nil => decide | cons _ hc _ _ => exact hc.1
          have hInvRc : v2HeapInv H1 (rcAdd1 (bagAdd tdc.bag Rkeep) lh') := by
            have hEq : RafterCur = rcAdd1 (bagAdd tdc.bag Rkeep) lh' := by
              funext q; simp only [RafterCur, bagAdd, v2BagOfOptPtr, rcAdd1]
              rw [ite_eq_right hLh'Ne0]; simp only [bagSingle]; split <;> omega
            exact hEq ▸ hInv1
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine v2HeapInv_dec hFr2 hInvRc
            (by
              unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem; simp only [BitVec.add_assoc];
              fperm hm2)
            fun _ Hf mf hle1f _ hInvF hmF => ?_
          have hleCf : LkHeapLeOn (HeapReach Hc (rcSupp (bagAdd tdc.bag Rkeep))) Hc Hf :=
            lkHeapLeOn_reach_trans
              (hleC1.anti fun p hp => heapReach_mono_roots
                (fun q hq => by
                  unfold rcSupp at hq ⊢; unfold bagAdd at hq; unfold RafterCur bagAdd; omega) hp)
              hle1f
          have hleCf_keep : LkHeapLeOn (HeapReach Hc (rcSupp Rkeep)) Hc Hf :=
            hleCf.anti fun p hp => heapReach_mono_roots
              (fun q hq => by unfold rcSupp at hq ⊢; unfold bagAdd; omega) hp
          have hle0f : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 Hf :=
            lkHeapLeOn_reach_trans hPres0c.2 hleCf_keep
          have hPres0f : LkDecodePreservesReach (H0, ext0) (Hf, extc) Rkeep
              (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
                ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr' F_ext mF → q ∈ mF) :=
            v2_pos_pres_trans (v2_pos_pres_upd rfl hPres0c)
              ⟨lkDecodePreservesOn_of_heapLeOn hleCf_keep (fun _ _ _ h => h), hleCf_keep⟩
          have hEnvF : sfSafeEnvInv (Hf, extc) envRaw envData :=
            sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnvC
              (lkDecodePreservesOn_of_heapLeOn
                (hleCf_keep.anti fun p hp => heapReach_mono_roots
                  (fun q hq => by unfold rcSupp at hq ⊢; unfold Rkeep bagAdd; omega) hp)
                (fun _ _ _ h => h)) hInvF.1.1
          have hTcF : sfSafeTcInv (Hf, extc) stRaw envRaw tdc :=
            sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTcC
              (lkDecodePreservesOn_of_heapLeOn
                (hleCf.anti fun p hp => heapReach_mono_roots
                  (fun q hq => by unfold rcSupp at hq ⊢; unfold bagAdd; omega) hp)
                (fun _ _ _ h => h))
          have hArF : v2EnvRecArityOk (Hf, extc) envData :=
            v2_pos_envRecArityOk_mono (R := bagEmpty) hEnvC hArC hInvF.1.1
              (hleCf_keep.anti fun p hp => heapReach_mono_roots
                (fun q hq => by
                  unfold rcSupp at hq ⊢; unfold bagAdd bagEmpty at hq
                  unfold Rkeep bagAdd; omega) hp)
          have hLctxF : LiveLctxChainMemSafe Hf lctxNodes lh :=
            v2_pos_lctx_mono hle0f v2Step hLctx0
              (by by_cases h1 : lh = 1#64
                  · exact Or.inl h1
                  · right; refine TwoZoneReach.root ?_
                    have h0 : lh ≠ 0#64 := by
                      cases hLctx0 with | nil => decide | cons _ hc _ _ => exact hc.1
                    unfold rcSupp Rkeep bagAdd v2BagOfOptPtr bagSingle
                    rw [ite_eq_right h0]; simp only [↓reduceIte]; omega)
          have hFrF : LkExtFramed extc
              (v2IndTcSliceMem st rt pool envRaw stRaw lh ln tmpErr' Hf extc envData tdc F_ext) :=
            fun q c hq mx hmx => v2ExtFramed_of_split (H := Hf) (rt := rt) (pool := pool)
              hSplit2 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
          have hmF' : (LkTwoZoneExtInv rt Hf LkPersistMap.empty extc ⋆
              v2IndTcSliceMem st rt pool envRaw stRaw lh ln tmpErr' Hf extc envData tdc F_ext)
                mf := by
            have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := Hc) (HB := Hf))
              (by unfold v2IndTcSliceMem at hmF; fperm hmF)
            have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := Hc) (HB := Hf)) (by fperm h1)
            unfold v2IndTcSliceMem; fperm h2
          sym =>
            fsteps
            ftactic =>
              exact hQ Hf mf ⟨htaL', hngLe', hPres0f,
                hrtNe, hCtxNe, hLctxNe, hEnvF, hTcF, hArF, hNgC, hLctxF, hInvF, hSplit2, hFrF,
                  hmF'⟩)
    fun J hJ => ?_
  by_cases hcur0 : cur = 0#64
  · subst hcur0
    have hInv1 : v2HeapInv Hc RafterCur := by
      have hEq : bagAdd tdc.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
          (bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
            rest))))) =
          RafterCur := by
        funext q; unfold RafterCur Rkeep bagAdd v2BagOfOptPtr bagEmpty; simp; omega
      exact hEq ▸ hInvC
    sym =>
      fsteps
      ftactic => exact ⟨Hc, LkHeapLeOn.refl _ Hc, hInv1, hmC⟩
  · have hInvRc : v2HeapInv Hc (rcAdd1 RafterCur cur) := by
      have hEq : bagAdd tdc.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
            rest))))) =
          rcAdd1 RafterCur cur := by
        funext q; simp only [RafterCur, Rkeep, bagAdd, v2BagOfOptPtr, rcAdd1]
        rw [ite_eq_right hcur0]; simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInvC
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine v2HeapInv_dec hFrC hInvRc hmC fun _ H1 m1 hleC1 _ hInv1 hm1 => ?_
        sym =>
          fsteps
          ftactic => exact ⟨H1, hleC1, hInv1, hm1⟩

/-! ## 4. `lk_v2_ind_check_positivity` (`22/32`) -/

/-- Exact WP spec of `lk_v2_ind_check_positivity(st, t)` (`0` leaks, restores `lctx`!). -/
@[expose] def lkV2IndCheckPositivitySpec (rt pool : BitVec 64) : Spec [i64, i64] [i32] :=
  fun (st, t, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln : BitVec 64) (tmpErr : BitVec 32)
      (nparams indName indConst ngPfx ngIdx nindices : BitVec 64)
      (params tmpArgs : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap)
      (envData : LkDecodeEnvData) (td : LkDecodeTcStateData) (lctxNodes : List (BitVec 64))
      (rest : Bag) (pfxNm indNm : LkName) (indConstE tE : LkExpr) (F : Mem 64 → Prop),
      let Rkeep := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
        rest))
      v2IndPosPre st rt pool envRaw stRaw lh ln tmpErr nparams indName indConst ngPfx ngIdx
        nindices params tmpArgs H ext envData td lctxNodes rest pfxNm indNm indConstE F m ∧
      LiveExprIn H t tE ∧ HeapReach H (rcSupp Rkeep) t ∧
      ∀ (rc : BitVec 32) (tmpErr' : BitVec 32) (ngIdx' : BitVec 64)
        (tmpArgs' : List (BitVec 64)) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
        v2IndPosPost st rt pool envRaw stRaw lh ln tmpErr' nparams indName indConst ngPfx ngIdx
          ngIdx' nindices params tmpArgs' H H' ext ext' envData td' lctxNodes rest F m' →
        Q (rc, ()) m'

theorem v2_pos_inc_step {Γ : Env} {st rt pool envRaw stRaw lh ln o : BitVec 64}
    {tmpErr : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctxNodes : List (BitVec 64)} {rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hoNe : o ≠ 0#64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxNodes rest F m)
    (hLive : LkLiveObjAtH H o)
    (hReach : o = 0#64 ∨ isTaggedScalar o = true ∨
      HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)))) o)
    (hQ : ∀ m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))))
        H (H.incAtN o 1) →
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr (H.incAtN o 1) ext envData td lctxNodes
        (bagAdd (v2BagOfOptPtr o) rest) F m' → Q () m') :
    Γ "lk_inc" [i64] [] (o, ()) m Q (fun _ _ _ _ => False) := by
  apply hInc
  have ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, hInv, hSplit, hFr, hm⟩ := hPre
  refine v2HeapInv_inc hInv hLive hReach hm fun m' hle hInv' hm' => ?_
  have hInvEq : v2HeapInv (H.incAtN o 1)
      (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr o)
        rest)))) := by
    have hEq : rcAdd1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) o =
        bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr o)
          rest))) := by
      funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hoNe]; simp only [bagSingle]; split <;> omega
    exact hEq ▸ hInv'
  have hEnv' : sfSafeEnvInv (H.incAtN o 1, ext) envRaw envData :=
    sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
      (lkDecodePreservesOn_of_heapLeOn (hle.anti fun _ _ => trivial) fun _ _ _ h => h) hInvEq.1.1
  have hTc' : sfSafeTcInv (H.incAtN o 1, ext) stRaw envRaw td :=
    sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
      (lkDecodePreservesOn_of_heapLeOn (hle.anti fun _ _ => trivial) fun _ _ _ h => h)
  have hAr' : v2EnvRecArityOk (H.incAtN o 1, ext) envData :=
    v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv hAr hInvEq.1.1 (hle.anti fun _ _ => trivial)
  have hLctx' : LiveLctxChainMemSafe (H.incAtN o 1) lctxNodes lh :=
    v2_pos_lctx_mono (P := fun _ => True) hle (fun _ _ _ _ => trivial) hLctx (Or.inr trivial)
  have hFr' : LkExtFramed ext
      (v2IndTcSliceMem st rt pool envRaw stRaw lh ln tmpErr (H.incAtN o 1) ext envData td F) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H.incAtN o 1) (rt := rt) (pool := pool)
      hSplit q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  have hm'' : (LkTwoZoneExtInv rt (H.incAtN o 1) LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln tmpErr (H.incAtN o 1) ext envData td F) m' := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H.incAtN o 1))
      (by unfold v2IndTcSliceMem at hm'; fperm hm')
    have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H.incAtN o 1)) (by fperm h1)
    unfold v2IndTcSliceMem; fperm h2
  exact hQ m' (hle.anti fun _ _ => trivial)
    ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg, hLctx', hInvEq, hSplit, hFr', hm''⟩

theorem v2_pos_dec_extra_step {Γ : Env} {st rt pool envRaw stRaw lh ln o : BitVec 64}
    {tmpErr : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctxNodes : List (BitVec 64)} {rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hoNe : o ≠ 0#64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxNodes
      (bagAdd (v2BagOfOptPtr o) rest) F m)
    (hQ : ∀ rv H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H' ext envData td lctxNodes rest F m' →
      Q (rv, ()) m') :
    Γ "lk_dec" [i64, i64] [i32] (rt, o, ()) m Q (fun _ _ _ _ => False) := by
  apply hDec
  have ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, hInv, hSplit, hFr, hm⟩ := hPre
  let Rrem := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hInvRc : v2HeapInv H (rcAdd1 Rrem o) := by
    have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr o) rest))) = rcAdd1 Rrem o := by
      funext q; simp only [Rrem, bagAdd, v2BagOfOptPtr, rcAdd1]
      rw [ite_eq_right hoNe]; simp only [bagSingle]; split <;> omega
    exact hEq ▸ hInv
  refine v2HeapInv_dec hFr hInvRc hm fun rv H' m' hle _ hInv' hm' => ?_
  have hEnv' : sfSafeEnvInv (H', ext) envRaw envData :=
    sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
      (lkDecodePreservesOn_of_heapLeOn
        (hle.anti fun p hp => heapReach_mono_roots
          (fun q hq => by unfold rcSupp at hq ⊢; unfold Rrem bagAdd; omega) hp)
        fun _ _ _ h => h) hInv'.1.1
  have hTc' : sfSafeTcInv (H', ext) stRaw envRaw td :=
    sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
      (lkDecodePreservesOn_of_heapLeOn
        (hle.anti fun p hp => heapReach_mono_roots
          (fun q hq => by unfold rcSupp at hq ⊢; unfold Rrem bagAdd; omega) hp)
        fun _ _ _ h => h)
  have hAr' : v2EnvRecArityOk (H', ext) envData :=
    v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv hAr hInv'.1.1
      (hle.anti fun p hp => heapReach_mono_roots
        (fun q hq => by
          unfold rcSupp at hq ⊢; unfold bagAdd bagEmpty at hq; unfold Rrem bagAdd; omega) hp)
  have hLctx' : LiveLctxChainMemSafe H' lctxNodes lh :=
    v2_pos_lctx_mono hle v2Step hLctx
      (by by_cases h1 : lh = 1#64
          · exact Or.inl h1
          · right; refine TwoZoneReach.root ?_
            have h0 : lh ≠ 0#64 := by cases hLctx with | nil => decide | cons _ hc _ _ => exact hc.1
            unfold rcSupp Rrem bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right h0];
              simp only [↓reduceIte]; omega)
  have hFr' : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln tmpErr H' ext envData
    td F) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool)
      hSplit q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  have hm'' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln tmpErr H' ext envData td F) m' := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H'))
      (by unfold v2IndTcSliceMem at hm'; fperm hm')
    have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H')) (by fperm h1)
    unfold v2IndTcSliceMem; fperm h2
  exact hQ rv H' m' hle ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg, hLctx', hInv', hSplit,
    hFr', hm''⟩

theorem v2_pos_mk_local_step {Γ : Env}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx nindices piExpr : BitVec 64}
    {tmpErr : BitVec 32} {params ta : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxNodes : List (BitVec 64)}
    {rest : Bag} {pfxNm un : LkName} {dom body : LkExpr} {bi : LkBinderInfo}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hMk : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hNgLe : ngIdx.toNat < 0xFFFFFFFF)
    (hPfx : LiveNameIn H ngPfx pfxNm) (hPi : LiveExprIn H piExpr (.forallE un dom body bi))
    (hPiR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag rest))) piExpr)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxNodes
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices params ta F) m)
    (hQ : ∀ fv H' lh' ln' ngIdx' lctxNodes' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd td.bag (bagAdd envData.bag rest)))))) H H' →
      (ngIdx' = ngIdx ∨ ngIdx' = ngIdx + 1#64) →
      (fv ≠ 0#64 → ∃ fid, LiveExprIn H' fv (.fvar fid)) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr H' ext envData td lctxNodes'
        (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx' nindices params ta F) m' →
      Q (fv, ()) m') :
    Γ "lk_v2_ind_mk_local_for" [i64, i64] [i64] (st, piExpr, ()) m Q (fun _ _ _ _ => False) := by
  apply hMk
  have ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, hInv, hSplit, hFr, hm⟩ := hPre
  let Rbase := bagAdd td.bag (bagAdd envData.bag rest)
  have hInvS : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)) := by
    have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
      ngPfx) rest))) =
        bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rbase) := by
      funext q; unfold Rbase bagAdd; omega
    exact hEq ▸ hInv
  let F_mk := cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
    array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆ F ⋆
    td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw
  refine ⟨rt, lh, ln, pool, ngPfx, ngIdx, H, ext, Rbase, lctxNodes, pfxNm, un, dom, body, bi, F_mk,
    hLctxNe, hNgNe, hNgLe, hLctx, hPfx, hPi, hPiR, hInvS,
    fun q c hq mx hmx => hFr q c hq mx (by
      dsimp only [F_mk] at hmx; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
      fperm hmx),
    by dsimp only [F_mk]; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm,
    fun fv H' lh' ln' ngIdx' lctxNodes' m' hle hng hLctx' hInv' hfv hm' => ?_⟩
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
    have hEq : bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx)
      Rbase)) =
        bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
          (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) := by
      funext q; unfold Rbase bagAdd; omega
    exact hEq ▸ hInv'
  have hEnv' : sfSafeEnvInv (H', ext) envRaw envData :=
    sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
      (lkDecodePreservesOn_of_heapLeOn
        (hle.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, Rbase, bagAdd] at hq ⊢; omega) hp)
        fun _ _ _ h => h) hInv''.1.1
  have hTc' : sfSafeTcInv (H', ext) stRaw envRaw td :=
    sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
      (lkDecodePreservesOn_of_heapLeOn
        (hle.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, Rbase, bagAdd] at hq ⊢; omega) hp)
        fun _ _ _ h => h)
  have hAr' : v2EnvRecArityOk (H', ext) envData :=
    v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv hAr hInv''.1.1
      (hle.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, Rbase, bagAdd, bagEmpty] at hq ⊢; omega) hp)
  have hSplit' := v2_pos_split_upd (lh2 := lh') (ln2 := ln') (e2 := tmpErr) (ng2 := ngIdx')
    (ta2 := ta) rfl hSplit
  have hFr' : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' tmpErr H' ext envData
    td
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx' nindices params ta F)) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool)
      hSplit' q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  have hm'' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' tmpErr H' ext envData td
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx' nindices params ta F))
          m' := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H'))
      (by dsimp only [F_mk] at hm'; fperm hm')
    have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H')) (by fperm h1)
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm h2
  exact hQ fv H' lh' ln' ngIdx' lctxNodes' m' hle hng
    (fun hne => have ⟨fid, _, hfvE, _⟩ := hfv.2 hne; ⟨fid, hfvE⟩)
    ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg, hLctx', hInv'', hSplit', hFr', hm''⟩

theorem v2_pos_inst1_step {Γ : Env}
    {st rt pool envRaw stRaw lh ln ep vp : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxNodes : List (BitVec 64)} {rest : Bag} {eE vE : LkExpr} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (he : LiveExprIn H ep eE)
    (heR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      rest)))) ep)
    (hv : LiveExprIn H vp vE)
    (hvR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      rest)))) vp)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxNodes rest F m)
    (hQ : ∀ r H' m', H ⊆_heap H' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 [vE] false)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H' ext envData td lctxNodes
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_expr_instantiate1" [i64, i64, i64] [i64] (rt, ep, vp, ()) m Q (fun _ _ _ _ => False) := by
  apply hInst
  have ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, hInv, hSplit, hFr, hm⟩ := hPre
  let Rall := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
  refine ⟨H, ext, Rall, eE, vE,
    v2IndTcSliceMem st rt pool envRaw stRaw lh ln tmpErr H ext envData td F,
    hInv, hFr, he, heR, hv, hvR, hm, fun r H' m' hle hInv' hrE hm' => ?_⟩
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr r) rest)))) := by
    by_cases hr0 : r = 0#64
    · subst hr0; rw [ite_eq_left rfl] at hInv'
      have hEq : Rall = bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr 0#64) rest))) := by
        funext q; unfold Rall bagAdd v2BagOfOptPtr bagEmpty; simp
      exact hEq ▸ hInv'
    · rw [ite_eq_right hr0] at hInv'
      have hEq : rcAdd1 Rall r = bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr r) rest))) := by
        funext q; simp only [Rall, bagAdd, v2BagOfOptPtr, rcAdd1]
        rw [ite_eq_right hr0]; simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv'
  have hEnv' : sfSafeEnvInv (H', ext) envRaw envData :=
    sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
      (lkDecodePreservesOn_of_heapLeOn (hle.anti fun _ _ => trivial) fun _ _ _ h => h) hInv''.1.1
  have hTc' : sfSafeTcInv (H', ext) stRaw envRaw td :=
    sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
      (lkDecodePreservesOn_of_heapLeOn (hle.anti fun _ _ => trivial) fun _ _ _ h => h)
  have hAr' : v2EnvRecArityOk (H', ext) envData :=
    v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv hAr hInv''.1.1 (hle.anti fun _ _ => trivial)
  have hLctx' : LiveLctxChainMemSafe H' lctxNodes lh :=
    v2_pos_lctx_mono (P := fun _ => True) hle (fun _ _ _ _ => trivial) hLctx (Or.inr trivial)
  have hFr' : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln tmpErr H' ext envData
    td F) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool)
      hSplit q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  have hm'' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln tmpErr H' ext envData td F) m' := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H'))
      (by unfold v2IndTcSliceMem at hm'; fperm hm')
    have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H')) (by fperm h1)
    unfold v2IndTcSliceMem; fperm h2
  exact hQ r H' m' hle hrE ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg, hLctx', hInv'', hSplit,
    hFr', hm''⟩

theorem v2_pos_whnf_step {Γ : Env} {rt pool : BitVec 64}
    {st envRaw stRaw lh ln e : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxNodes : List (BitVec 64)} {rest : Bag} {eE : LkExpr} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hWhnf : Γ.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxNodes rest F m)
    (he : LiveExprIn H e eE)
    (heR : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) e)
    (hQ : ∀ r tmpErr' H' ext' td' m',
      LkDecodePreservesReach (H, ext) (H', ext') (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        rest))
        (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr' F mF → q ∈ mF) →
      (r = 0#64 → tmpErr' ≠ 0#32) →
      (r ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r rE) →
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr' H' ext' envData td' lctxNodes
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_v2_ind_tc_whnf" [i64, i64] [i64] (st, e, ()) m Q (fun _ _ _ _ => False) := by
  apply hWhnf
  have ⟨hrtNe, hCtxNe, hLctxNe, _, _, _, _, _, _, _, _, _⟩ := hPre
  refine ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, envData, td, lctxNodes, rest, eE, F,
    hPre, he, heR, fun r tmpErr' H' ext' td' m' hPost h0 h1 => ?_⟩
  have ⟨hPres, hEnv', hTc', hAr', hNg', hLctx', hInv', hSplit', hFr', hm'⟩ := hPost
  have hInvS : v2HeapInv H' (bagAdd td'.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr r) rest)))) := by
    have hEq : bagAdd (v2BagOfOptPtr r) (bagAdd td'.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr
      lh) rest))) =
        bagAdd td'.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r)
          rest))) := by
      funext q; simp only [bagAdd]; omega
    exact hEq ▸ hInv'
  exact hQ r tmpErr' H' ext' td' m' hPres h0 h1
    ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg', hLctx', hInvS, hSplit', hFr', hm'⟩

theorem v2_pos_liveName_ne_zero {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [h]; decide
  | str _ _ => rcases h with ⟨_, _, hc, _, _⟩; exact hc.1
  | num _ _ => rcases h with ⟨_, _, hc, _, _⟩; exact hc.1

theorem v2_pos_forall_body_get {rt p : BitVec 64} {H : LkHeapMap} {un : LkName}
    {dom body : LkExpr} {bi : LkBinderInfo} (he : LiveExprIn H p (.forallE un dom body bi)) :
    ∃ bP : BitVec 64, LiveExprIn H bP body ∧ TwoZoneEdge H LkPersistMap.empty p bP ∧
      (∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (bP, ()) m → lkCtorGetSpec (p, 2#32, ()) m Q X) := by
  rcases he with ⟨uP, dP, bP, hc, _, _, hb⟩
  refine ⟨bP, hb, Or.inl ⟨7, [uP, dP, bP], _, hc, by simp⟩, fun m hinv Q X hq => ?_⟩
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨F, hm⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm; simp only [LkObjPayload.atPtr] at hm
    have hsp := array64_split_idx (a := p + 8#64) (xs := [uP, dP, bP]) (i := 2) (by simp)
      (by simp) (by fperm hm)
    obtain ⟨mC, mR, hu, hd, hmC, _⟩ := sep_iff.mp hsp
    have hOff : p + 8#64 + (BitVec.setWidth 64 2#32 <<< 3) = p + 8#64 + BitVec.ofNat 64 2 * 8#64 :=
      rfl
    exact ⟨bP, Eq mR, sep_iff.mpr ⟨mC, mR, hu, hd, by rw [hOff]; exact hmC, rfl⟩, hq⟩
  · cases hp

theorem v2_pos_lctx_live_info {H : LkHeapMap} {lctxNodes : List (BitVec 64)} {lh : BitVec 64}
    (hLctx : LiveLctxChainMemSafe H lctxNodes lh) :
    lh ≠ 0#64 ∧ LkLiveObjAtH H lh ∧
      (lh = 0#64 ∨ isTaggedScalar lh = true ∨
        ∀ R : Bag, (∀ q, v2BagOfOptPtr lh q ≤ R q) → HeapReach H (rcSupp R) lh) := by
  cases hLctx with
  | nil => exact ⟨by decide, Or.inr (Or.inl (by decide)), Or.inr (Or.inl (by decide))⟩
  | cons _ hc _ _ =>
    refine ⟨hc.1, ?_, Or.inr (Or.inr fun R hR => TwoZoneReach.root ?_)⟩
    · rcases hc with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩; exact Or.inr (Or.inr ⟨o, ho⟩); cases hp
    · have h1 := hR lh; simp only [v2BagOfOptPtr] at h1; rw [ite_eq_right hc.1] at h1
      simp only [bagSingle, ↓reduceIte] at h1; unfold rcSupp; omega

theorem v2_pos_set_err_pre {st rt pool envRaw stRaw lh ln : BitVec 64}
    {e1 e2 : BitVec 32} {nparams indName indConst ngPfx ng nindices : BitVec 64}
    {params ta : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxNodes : List (BitVec 64)}
    {rest : Bag} {F : Mem 64 → Prop} {m1 m2 : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln e1 H ext envData td lctxNodes rest
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta F) m1)
    (hm2 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln e2 H ext envData td
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta F)) m2) :
    v2IndTcPre st rt pool envRaw stRaw lh ln e2 H ext envData td lctxNodes rest
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta F) m2 := by
  have ⟨a, b, c, d, e, f, g, h, i, hSplit, _, _⟩ := hPre
  have hSplit2 := v2_pos_split_upd (lh2 := lh) (ln2 := ln) (e2 := e2) (ng2 := ng) (ta2 :=
    ta) rfl hSplit
  have hFr2 : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln e2 H ext envData td
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta F)) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool)
      hSplit2 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  exact ⟨a, b, c, d, e, f, g, h, i, hSplit2, hFr2, hm2⟩

theorem v2_pos_liveExpr_liveObj {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : LkLiveObjAtH H p := by
  have hC : ∀ {tg objs sc}, LkTwoZoneCtor H LkPersistMap.empty p tg objs sc → LkLiveObjAtH H p := by
    intro tg objs sc ⟨_, _, h⟩
    rcases h with ⟨o, ho, _⟩ | ⟨_, hp, _⟩; exact Or.inr (Or.inr ⟨o, ho⟩); cases hp
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, hc, _⟩; exact hC hc
  | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact hC hc
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact hC hc
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact hC hc

theorem v2_pos_tcPre_rebag {st rt pool envRaw stRaw lh ln : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxNodes : List (BitVec 64)} {R1 R2 : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hEq : ∀ q, R1 q = R2 q)
    (h : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxNodes R1 F m) :
    v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxNodes R2 F m := by
  have ⟨a, b, c, d, e, f, g, h1, hInv, j, k, l⟩ := h
  have hB : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) R1)) =
      bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) R2)) := by
    funext q; simp only [bagAdd, hEq q]
  exact ⟨a, b, c, d, e, f, g, h1, hB ▸ hInv, j, k, l⟩

theorem v2_pos_has_occ_step {Γ : Env} {st rt pool envRaw stRaw lh ln : BitVec 64}
    {te : BitVec 32} {nm e : BitVec 64} {nmV : LkName} {eE : LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxNodes : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [i32] → Mem 64 → Prop}
    (hOcc : Γ.Has "lk_v2_ind_has_occ" lkV2IndHasOccSpec)
    (hTc : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxNodes rest F m)
    (hNm : LiveNameIn H nm nmV)
    (hNmR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      rest)))) nm)
    (hE : LiveExprIn H e eE)
    (hER : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      rest)))) e)
    (hQ : ∀ (r : BitVec 32) m', (r = 0#32 ∨ r = 1#32 ∨ r = 2#32) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxNodes rest F m' → Q (r,
        ()) m') :
    Γ "lk_v2_ind_has_occ" [i64, i64, i64, i64] [i32] (rt, pool, nm, e, ()) m Q (fun _ _ _ _ =>
      False) := by
  apply hOcc; have ⟨a, b, c, d, e1, f, g, h1, hInv, j, hFr, hm⟩ := hTc
  exact ⟨H, ext, bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)), nmV, eE,
    v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext envData td F,
    hInv, hFr, hNm, hNmR, hE, hER, hm,
    fun r m' hr hm' => hQ r m' hr ⟨a, b, c, d, e1, f, g, h1, hInv, j, hFr, hm'⟩⟩

theorem v2_pos_valid_app_step {Γ : Env} {st rt pool envRaw stRaw lh ln : BitVec 64}
    {te : BitVec 32} {nparams indName indConst ngPfx ng nindices t : BitVec 64}
    {params ta : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxNodes : List (BitVec 64)}
    {rest : Bag} {tE indConstE : LkExpr} {indNm : LkName} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [i32] → Mem 64 → Prop}
    (hValApp : Γ.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hpL : params.length = 16) (htaL : ta.length = 32)
    (hTc : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxNodes rest
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta F) m)
    (htE : LiveExprIn H t tE)
    (htR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      rest)))) t)
    (hIndC : LiveExprIn H indConst indConstE)
    (hIndCR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      rest)))) indConst)
    (hIndNm : LiveNameIn H indName indNm)
    (hIndNmR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      rest)))) indName)
    (hParLive : ∀ k, k < nparams.toNat → (hk : k < params.length) →
      ∃ pe, LiveExprIn H (params[k]'hk) pe ∧
        HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))))
          (params[k]'hk))
    (hQ : ∀ (vid : BitVec 32) (taV : List (BitVec 64)) mV,
      (vid = 0#32 ∨ vid = 1#32 ∨ vid = 2#32) → taV.length = 32 →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxNodes rest
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params taV F) mV →
      Q (vid, ()) mV) :
    Γ "lk_v2_ind_is_valid_app" [i64, i64, i64] [i32] (st, t, 0#64, ()) m Q (fun _ _ _ _ =>
      False) := by
  apply hValApp
  have ⟨a, b, c, d, e1, f, g, h1, hInv, hSplit, hFr, hm⟩ := hTc
  let Rfull := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
  let F_va := cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
    td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw
  refine ⟨rt, pool, nparams, indName, indConst, nindices, params, ta, [],
    H, ext, Rfull, tE, indConstE, indNm, F_va,
    hnpLe, hniLe, hpL, htaL, fun h => absurd rfl h, hInv,
    htE, htR, hIndC, hIndCR, hIndNm, hIndNmR, hParLive,
    fun q cc hq mx hmx => hFr q cc hq mx (by
      dsimp only [F_va] at hmx; simp only [↓reduceIte, sep_emp] at hmx
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm hmx),
    by
      dsimp only [F_va]; simp only [↓reduceIte, sep_emp]
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm,
    fun vid taV _ mV hvid htaV _ _ hmV => ?_⟩
  have hSplitV := v2_pos_split_upd (lh2 := lh) (ln2 := ln) (e2 := te) (ng2 := ng) (ta2 := taV) (by
    omega) hSplit
  have hFrV : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext envData td
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params taV F)) :=
    fun q cc hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool)
      hSplitV q cc hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  exact hQ vid taV mV hvid htaV ⟨a, b, c, d, e1, f, g, h1, hInv, hSplitV, hFrV,
    by
      dsimp only [F_va] at hmV; simp only [↓reduceIte] at hmV
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm hmV⟩

private abbrev v2PosKeepPres
    (st rt pool envRaw stRaw nparams indName indConst ngPfx nindices : BitVec 64)
    (params : List (BitVec 64)) (H0 HI : LkHeapMap) (ext0 extI : AllocMap)
    (envData : LkDecodeEnvData) (Rkeep : Bag) (F : Mem 64 → Prop)
    (lhI lnI ngI : BitVec 64) (teI : BitVec 32) (taI : List (BitVec 64)) : Prop :=
  LkDecodePreservesReach (H0, ext0) (HI, extI) Rkeep
    (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lhI lnI teI
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI F)
        mX → q ∈ mX)

private theorem v2_pos_pres_le
    {st rt pool envRaw stRaw nparams indName indConst ngPfx nindices : BitVec 64}
    {params ta : List (BitVec 64)} {H0 H1 H2 : LkHeapMap} {ext0 ext1 : AllocMap}
    {envData : LkDecodeEnvData} {Rkeep B : Bag} {F : Mem 64 → Prop}
    {lh ln ng : BitVec 64} {te : BitVec 32}
    (hSub : ∀ q, Rkeep q ≤ B q)
    (hPres : v2PosKeepPres st rt pool envRaw stRaw nparams indName indConst ngPfx nindices
      params H0 H1 ext0 ext1 envData Rkeep F lh ln ng te ta)
    (hle : LkHeapLeOn (HeapReach H1 (rcSupp B)) H1 H2) :
    v2PosKeepPres st rt pool envRaw stRaw nparams indName indConst ngPfx nindices
      params H0 H2 ext0 ext1 envData Rkeep F lh ln ng te ta := by
  have hleK : LkHeapLeOn (HeapReach H1 (rcSupp Rkeep)) H1 H2 :=
    hle.anti fun _ hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp] at hq ⊢; have := hSub q; omega) hp
  exact v2_pos_pres_trans hPres ⟨lkDecodePreservesOn_of_heapLeOn hleK (fun _ _ _ h => h), hleK⟩

private theorem v2_pos_pres_whnf
    {st rt pool envRaw stRaw nparams indName indConst ngPfx nindices : BitVec 64}
    {params ta : List (BitVec 64)} {H0 H1 H2 : LkHeapMap} {ext0 ext1 ext2 : AllocMap}
    {envData : LkDecodeEnvData} {Rkeep B : Bag} {F : Mem 64 → Prop}
    {lh ln ng : BitVec 64} {te1 te2 : BitVec 32}
    (hSub : ∀ q, Rkeep q ≤ B q)
    (hPres : v2PosKeepPres st rt pool envRaw stRaw nparams indName indConst ngPfx nindices
      params H0 H1 ext0 ext1 envData Rkeep F lh ln ng te1 ta)
    (hPresW : LkDecodePreservesReach (H1, ext1) (H2, ext2) B
      (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
        ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te2
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta F)
          mX → q ∈ mX)) :
    v2PosKeepPres st rt pool envRaw stRaw nparams indName indConst ngPfx nindices
      params H0 H2 ext0 ext2 envData Rkeep F lh ln ng te2 ta :=
  v2_pos_pres_trans (v2_pos_pres_upd rfl hPres)
    ⟨hPresW.1.mono (fun q hq => by have := hSub q; omega) (fun _ h => h),
     hPresW.2.anti fun _ hp => heapReach_mono_roots (fun q hq => by have := hSub q; omega) hp⟩

private theorem v2_pos_open_occ {st rt pool envRaw stRaw lh ln : BitVec 64} {te : BitVec 32}
    {nparams indName indConst ngPfx ng nindices : BitVec 64} {params ta : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxNodes : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hTc : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxNodes rest
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta F) m) :
    (cell64 (st + 8#64) pool ⋆ cell64 (st + 64#64) indName ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
       cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
       sfLocalCtxMem (st + 168#64) lh ln pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       cell64 (st + 48#64) nparams ⋆ cell64 (st + 104#64) indConst ⋆
       sfNameGenMem (st + 192#64) ngPfx ng ⋆ cell64 (st + 216#64) nindices ⋆
       array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆ F ⋆
       td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw)) m := by
  have hm := hTc.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm

theorem lk_v2_ind_check_positivity_wp (Γ : Env) {rt pool : BitVec 64}
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hWhnf : Γ.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool))
    (hOcc : Γ.Has "lk_v2_ind_has_occ" lkV2IndHasOccSpec)
    (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hValApp : Γ.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec) :
    ∀ xs m Q, lkV2IndCheckPositivitySpec rt pool xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_v2_ind_check_positivity.body xs m Q (fun _ _ _ _ => False) := by
  dsimp [lk_v2_ind_check_positivity]; rintro ⟨st, t, ⟨⟩⟩ m0 Q
    ⟨envRaw, stRaw, lh, ln, tmpErr0, nparams, indName, indConst, ngPfx, ngIdx0, nindices,
      params, tmpArgs0, H0, ext0, envData, td0, lctxNodes, rest, pfxNm, indNm, indConstE, tE, F,
      hPos0, ht0, htR0, hQ⟩
  unfold Func.wp lk_v2_ind_check_positivity_body
  have ⟨hNgNe, hNgBud, hnpLe, hniLe, hpL, htaL0, hPfx0, hIndNm0, hIndNmR0, hIndC0, hIndCR0,
    hParLive0, hTc0⟩ := hPos0
  have ⟨hrtNe, hCtxNe, hLctxNe, _, _, _, _, hLctx0, _, _, _, hmTc0⟩ := hTc0
  let Rkeep := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))
  obtain ⟨hLhNe0, hLhLive0, hLhR⟩ := v2_pos_lctx_live_info hLctx0
  have hLhReach0 : lh = 0#64 ∨ isTaggedScalar lh = true ∨
      HeapReach H0 (rcSupp (bagAdd td0.bag Rkeep)) lh :=
    hLhR.imp id (fun h => h.imp id (fun f => f _ (fun q => by simp only [Rkeep, bagAdd]; omega)))
  have hmInit : (cell64 st rt ⋆ cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆ cell64 (st + 16#64) envRaw ⋆
       cell (t := i32) (st + 164#64) tmpErr0 ⋆ cell64 (st + 184#64) pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params tmpArgs0 F ⋆
       td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ envData.mem (H0, ext0) envRaw)) m0 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hmTc0
    simp only [BitVec.add_assoc] at hmTc0; fperm hmTc0
  sym => fsteps; ftactic =>
    clear hmInit
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine v2_pos_inc_step hInc hLhNe0 hTc0 hLhLive0 hLhReach0 fun m1 hle01 hTc1 => ?_
    let H1 : LkHeapMap := LkHeapMap.incAtN H0 lh 1
    have htNe0 : t ≠ 0#64 := (v2_pos_expr_info (rt := rt) ht0).1
    have ht1 : LiveExprIn H1 t tE := liveExprIn_mono_on hle01 v2Step htR0 ht0
    have htLive1 : LkLiveObjAtH H1 t := v2_pos_liveExpr_liveObj ht1
    have htR1 : HeapReach H1 (rcSupp Rkeep) t := v2RMono hle01 htR0
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_pos_inc_step hInc htNe0 hTc1 htLive1
        (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
          unfold rcSupp at hq ⊢; unfold Rkeep bagAdd at hq; unfold bagAdd; omega) htR1)))
        fun m2 hle12 hTc2 => ?_
      let H2 : LkHeapMap := LkHeapMap.incAtN H1 t 1
      have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H2 :=
        lkHeapLeOn_reach_trans hle01
          (hle12.anti fun _ hp => heapReach_mono_roots
            (fun q hq => by unfold rcSupp at hq ⊢; unfold Rkeep bagAdd at hq; unfold bagAdd; omega)
            hp)
      have hPres02 : v2PosKeepPres st rt pool envRaw stRaw nparams indName indConst ngPfx nindices
          params H0 H2 ext0 ext0 envData Rkeep F lh ln ngIdx0 tmpErr0 tmpArgs0 :=
        ⟨lkDecodePreservesOn_of_heapLeOn hle02 (fun _ _ _ h => h), hle02⟩
      have ht2 : LiveExprIn H2 t tE := liveExprIn_mono_on hle02 v2Step htR0 ht0
      sym => fsteps_nogrp; ftactic => {
  -- Outer `Expr.group` joining the `while (steps < 256)` loop into the epilogue!
  refine wp_join_group (ts := [i64, i32, i64])
    (fun (curF, rcF, stepsF, _) mF =>
      ∃ (lhF lnF ngF : BitVec 64) (tmpErrF : BitVec 32) (taF : List (BitVec 64))
        (HF : LkHeapMap) (extF : AllocMap) (tdF : LkDecodeTcStateData) (lctxNF : List (BitVec 64)),
        taF.length = 32 ∧ ngF.toNat ≤ ngIdx0.toNat + 256 ∧
        v2PosKeepPres st rt pool envRaw stRaw nparams indName indConst ngPfx nindices params
          H0 HF ext0 extF envData Rkeep F lhF lnF ngF tmpErrF taF ∧
        v2IndTcPre st rt pool envRaw stRaw lhF lnF tmpErrF HF extF envData tdF lctxNF
          (bagAdd (v2BagOfOptPtr curF) (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngF nindices params taF F) mF)
    (fun _J (curF, rcF, stepsF, _) mF
      ⟨lhF, lnF, ngF, tmpErrF, taF, HF, extF, tdF, lctxNF, htaF, hngF, hPres0F, hTcF⟩ => by
      -- Step through `if (steps >= 256 && rc == 0) { rc = 13; }` into `v2_pos_epilogue_step`!
      refine wp_join_group (ts := [i32]) (fun (rcOut, _) mOut => mOut = mF)
        (fun _J2 (rcOut, _) mOut hEq => by
          subst hEq
          exact v2_pos_epilogue_step hDec htaF hngF hLctx0 hPres0F hTcF
            fun Hf mf hPost => hQ rcOut tmpErrF ngF taF Hf extF tdF mf hPost)
        fun J2 hJ2 => by
          by_cases hs256 : 256 ≤ stepsF.toNat
          · have hult : stepsF.ult 256#64 = false := by simp [BitVec.ult]; omega
            by_cases hrc0 : rcF = 0#32
            · subst hrc0; sym => fsteps; ftactic => rfl
            · sym => fsteps; ftactic => rfl
          · have hult : stepsF.ult 256#64 = true := by simp [BitVec.ult]; omega
            sym => fsteps; ftactic => rfl)
    fun Jbrk hJbrk => ?_
  -- Main `while (steps < 256ULL)` loop (`ts := [i64, i64]` for `(cur, steps)`)!
  let invP : (BitVec 64 × BitVec 64 × LkExpr × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 ×
      List (BitVec 64) × LkHeapMap × AllocMap × LkDecodeTcStateData × List (BitVec 64)) →
      Mem 64 → Prop :=
    fun ⟨cur, steps, curE, lhI, lnI, ngI, teI, taI, HI, extI, tdI, lctxNI⟩ m =>
      steps.toNat ≤ 256 ∧ taI.length = 32 ∧ ngI.toNat ≤ ngIdx0.toNat + steps.toNat ∧
      cur ≠ 0#64 ∧ LiveExprIn HI cur curE ∧
      v2PosKeepPres st rt pool envRaw stRaw nparams indName indConst ngPfx nindices params
        H0 HI ext0 extI envData Rkeep F lhI lnI ngI teI taI ∧
      v2IndTcPre st rt pool envRaw stRaw lhI lnI teI HI extI envData tdI lctxNI
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
          rest)))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI F) m
  refine wp_while_record (ts := [i64, i64])
    (fun s => (s.1, s.2.1, ())) (fun s => 256 - s.2.1.toNat) (fun _ => True) invP emp
    (fun _L hL => by
      sym => fsteps; ftactic =>
        exact hL (t, 0#64, tE, lh, ln, ngIdx0, tmpErr0, tmpArgs0, H2, ext0, td0, lctxNodes) m2
          trivial (by rw [sep_emp]; exact ⟨by decide, htaL0, by simp, htNe0, ht2, hPres02, hTc2⟩))
    fun _L ⟨cur, steps, curE, lhI, lnI, ngI, teI, taI, HI, extI, tdI, lctxNI⟩ mI _ hmI ihP => ?_
  rw [sep_emp] at hmI
  rcases hmI with ⟨hstepsLe, htaI, hngI, hcurNe, hcurE, hPresI, hTcI⟩
  dsimp only [Blocks.get]
  by_cases hLt256 : steps.toNat < 256
  · have hult256 : steps.ult 256#64 = true := by simpa [BitVec.ult] using hLt256
    have hcurRI : HeapReach HI (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhI)
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
          rest)))))) cur :=
      TwoZoneReach.root (by unfold rcSupp bagAdd v2BagOfOptPtr bagSingle
                            rw [ite_eq_right hcurNe]; simp only [↓reduceIte]; omega)
    sym => fsteps; ftactic =>
      -- 1. `w = lk_v2_ind_tc_whnf(st, cur)`
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_pos_whnf_step hWhnf hTcI hcurE hcurRI
        fun w teW HW extW tdW mW hPresIW hw0 hw1 hTcW => ?_
      have hPres0W := v2_pos_pres_whnf (fun q => by simp only [Rkeep, bagAdd]; omega) hPresI hPresIW
      -- 2. `lk_dec(rt, cur)`
      have hTcW_swap := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
        (fun q => by simp only [bagAdd]; omega) hTcW
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine v2_pos_dec_extra_step hDec hcurNe hTcW_swap fun _ HD mD hleWD hTcD => ?_
        have hPres0D := v2_pos_pres_le (fun q => by simp only [Rkeep, bagAdd]; omega) hPres0W hleWD
        by_cases hwZero : w = 0#64
        · subst hwZero
          have hmErrD : (cell (t := i32) (st + 164#64) teW ⋆
              (LkTwoZoneExtInv rt HD LkPersistMap.empty extW ⋆ cell64 st rt ⋆
               cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lhI lnI pool ⋆
               sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
               v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI F ⋆
               tdW.mem (HD, extW) stRaw rt pool envRaw ⋆ envData.mem (HD, extW) envRaw)) mD := by
            have hm := hTcD.2.2.2.2.2.2.2.2.2.2.2
            unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm
          sym => fsteps; ftactic =>
            exact ⟨lhI, lnI, ngI, teW, taI, HD, extW, tdW, lctxNI, htaI, by omega, hPres0D, hTcD⟩
        · -- `w ≠ 0#64`: `ho = lk_v2_ind_has_occ(rt, st->pool, st->ind_name, w)`
          have ⟨_, wE, hwEW⟩ := hw1 hwZero
          have hwED : LiveExprIn HD w wE := liveExprIn_mono_on hleWD v2Step
            (TwoZoneReach.root (by unfold rcSupp bagAdd v2BagOfOptPtr bagSingle
                                   rw [ite_eq_right hwZero]; simp only [↓reduceIte]; omega)) hwEW
          have hIndNmD : LiveNameIn HD indName indNm :=
            liveNameIn_mono_on hPres0D.2 v2Step hIndNmR0 hIndNm0
          have hIndNmRD : HeapReach HD (rcSupp Rkeep) indName := v2RMono hPres0D.2 hIndNmR0
          have ⟨_, _, _, _, _, _, _, _, hInvD, _, _, _⟩ := hTcD
          have hmOcc := v2_pos_open_occ hTcD
          sym => fsteps; ftactic => {
  clear hmOcc
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine v2_pos_has_occ_step hOcc hTcD hIndNmD
    (heapReach_mono_roots (fun q hq => by simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega)
      hIndNmRD)
    hwED (TwoZoneReach.root (by unfold rcSupp bagAdd v2BagOfOptPtr bagSingle
                                rw [ite_eq_right hwZero]; simp only [↓reduceIte]; omega))
    fun ho mO _ hTcO => ?_
  have hmO := hTcO.2.2.2.2.2.2.2.2.2.2.2
  by_cases hHo2 : ho = 2#32
  · subst hHo2
    sym => fsteps; ftactic =>
      exact ⟨lhI, lnI, ngI, teW, taI, HD, extW, tdW, lctxNI, htaI, by omega, hPres0D, hTcO⟩
  · by_cases hHo0 : ho = 0#32
    · subst hHo0
      sym => fsteps; ftactic =>
        exact ⟨lhI, lnI, ngI, teW, taI, HD, extW, tdW, lctxNI, htaI, by omega, hPres0D, hTcO⟩
    · -- Check `lk_obj_tag(w) == 7`!
      have hLhO : LkLiveHeapInv rt HD mO :=
        lkTwoZoneExt_to_liveHeapInv (by fperm hmO : (LkTwoZoneExtInv rt HD LkPersistMap.empty
          extW ⋆ _) mO) hInvD.1.2.2.2.2.2.1
      obtain ⟨_, _, tagW, _, hTagW, _, hFor7⟩ := v2_pos_expr_info (rt := rt) hwED
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine hTagW mO hLhO _ _ ?_
        by_cases hIsFor : tagW = 7
        · subst hIsFor
          obtain ⟨unW, domW, bodyW, biW, _, dP, bP, rfl, _, hdL, hbL, _, hedD, hedB, hGetD,
            hGetB⟩ := hFor7 rfl
          have hmOccD := v2_pos_open_occ hTcO
          sym => fsteps; ftactic =>
            clear hmOccD
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine hGetD mO hLhO _ _ ?_
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_pos_has_occ_step hOcc hTcO hIndNmD
                (heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hIndNmRD)
                hdL (TwoZoneReach.step (TwoZoneReach.root (by
                  unfold rcSupp bagAdd v2BagOfOptPtr bagSingle
                  rw [ite_eq_right hwZero]; simp only [↓reduceIte]; omega)) hedD)
                fun dho mO2 _ hTcO2 => ?_
              by_cases hDho2 : dho = 2#32
              · subst hDho2
                sym => fsteps; ftactic =>
                  exact ⟨lhI, lnI, ngI, teW, taI, HD, extW, tdW, lctxNI, htaI, by omega, hPres0D,
                    hTcO2⟩
              · by_cases hDho0 : dho = 0#32
                · subst hDho0
                  -- `loc = lk_v2_ind_mk_local_for(st, w)`
                  have hPfxD : LiveNameIn HD ngPfx pfxNm := liveNameIn_mono_on hPres0D.2 v2Step
                    (TwoZoneReach.root (by
                      have h0 : ngPfx ≠ 0#64 := v2_pos_liveName_ne_zero hPfx0
                      simp only [Rkeep, bagAdd, v2BagOfOptPtr]
                      rw [ite_eq_right h0]; simp only [bagSingle, ↓reduceIte]; omega)) hPfx0
                  have hTcO2_s := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx)
                    (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh) rest)))
                    (fun q => by simp only [bagAdd]; omega) hTcO2
                  sym => fsteps; ftactic => {
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine v2_pos_mk_local_step hMkLoc hNgNe (by omega) hPfxD hwED
    (TwoZoneReach.root (by unfold rcSupp bagAdd v2BagOfOptPtr bagSingle
                           rw [ite_eq_right hwZero]; simp only [↓reduceIte]; omega))
    hTcO2_s fun loc HM lhM lnM ngM lctxNM mM hleDM hngM hlocFv hTcM => ?_
  have hPres0M := v2_pos_pres_upd (lh2 := lhM) (ln2 := lnM) (e2 := teW) (ng2 := ngM) (ta2 := taI)
    rfl (v2_pos_pres_le (fun q => by simp only [Rkeep, bagAdd]; omega) hPres0D hleDM)
  have hngMLe : ngM.toNat ≤ ngIdx0.toNat + (steps.toNat + 1) := by
    rcases hngM with rfl | rfl
    · omega
    · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  by_cases hLoc0 : loc = 0#64
  · subst hLoc0
    have hTcM' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr w)
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (fun q => by simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTcM
    sym => fsteps; ftactic =>
      exact ⟨lhM, lnM, ngM, teW, taI, HM, extW, tdW, lctxNM, htaI, by omega, hPres0M, hTcM'⟩
  -- `nxt = lk_expr_instantiate1(rt, lk_ctor_get(w, 2), loc)`
  · have ⟨fid, hlocE⟩ := hlocFv hLoc0
    have hLhM : LkLiveHeapInv rt HM mM :=
      lkTwoZoneExt_to_liveHeapInv (by
        have hm := hTcM.2.2.2.2.2.2.2.2.2.2.2
        fperm hm : (LkTwoZoneExtInv rt HM LkPersistMap.empty extW ⋆ _) mM)
        hTcM.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    have hwEM : LiveExprIn HM w (.forallE unW domW bodyW biW) :=
      liveExprIn_mono_on hleDM v2Step (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hwZero]
        simp only [bagSingle, ↓reduceIte]; omega)) hwED
    obtain ⟨bPM, hbLM, hedBM, hGetBM⟩ := v2_pos_forall_body_get (rt := rt) hwEM
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine hGetBM mM hLhM _ _ ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine v2_pos_inst1_step hInst hbLM
          (TwoZoneReach.step (TwoZoneReach.root (by
            unfold rcSupp bagAdd v2BagOfOptPtr bagSingle
            rw [ite_eq_right hwZero]; simp only [↓reduceIte]; omega)) hedBM)
          hlocE (TwoZoneReach.root (by
            unfold rcSupp bagAdd v2BagOfOptPtr bagSingle
            rw [ite_eq_right hLoc0]; simp only [↓reduceIte]; omega))
          hTcM fun nxt HN mN hleMN hnxtE hTcN => ?_
        -- `lk_dec(rt, loc)` then `lk_dec(rt, w)`
        have hTcN_s1 := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr loc)
          (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr nxt)
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
          (fun q => by simp only [bagAdd]; omega) hTcN
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_dec_extra_step hDec hLoc0 hTcN_s1 fun _ HN1 mN1 hleNN1 hTcN1 => ?_
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            refine v2_pos_dec_extra_step hDec hwZero hTcN1 fun _ HN2 mN2 hleN12 hTcN2 => ?_
            have hPres0N2 :=
              v2_pos_pres_le (fun q => by simp only [Rkeep, bagAdd]; omega)
                (v2_pos_pres_le (fun q => by simp only [Rkeep, bagAdd]; omega)
                  (v2_pos_pres_le (fun _ => Nat.le_refl _) hPres0M (hleMN.anti fun _ _ => trivial))
                  hleNN1)
                hleN12
            by_cases hNxt0 : nxt = 0#64
            · subst hNxt0
              sym => fsteps; ftactic =>
                exact ⟨lhM, lnM, ngM, teW, taI, HN2, extW, tdW, lctxNM, htaI, by omega, hPres0N2,
                  hTcN2⟩
            · have hnxtEN2 : LiveExprIn HN2 nxt (bodyW.instantiatePure 0 [.fvar fid] false) :=
                liveExprIn_mono_on
                  (lkHeapLeOn_reach_trans
                    (hleNN1.anti fun _ hp => heapReach_mono_roots
                      (fun q hq => by unfold rcSupp bagAdd at hq ⊢; omega) hp)
                    hleN12)
                  v2Step
                  (TwoZoneReach.root (by
                    unfold rcSupp bagAdd v2BagOfOptPtr bagSingle
                    rw [ite_eq_right hNxt0]; simp only [↓reduceIte]; omega))
                  (hnxtE hNxt0)
              have hs1 : (steps + 1 : BitVec 64).toNat = steps.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              sym => fsteps; ftactic =>
                exact ihP (nxt, steps + 1, _, lhM, lnM, ngM, teW, taI, HN2, extW, tdW, lctxNM) mN2
                  (by dsimp only; rw [hs1]; omega) trivial
                  (by rw [sep_emp]; exact ⟨by rw [hs1]; omega, htaI, by rw [hs1]; omega, hNxt0,
                    hnxtEN2, hPres0N2, hTcN2⟩)
                  }
                · sym => fsteps; ftactic =>
                    exact ⟨lhI, lnI, ngI, teW, taI, HD, extW, tdW, lctxNI, htaI, by omega, hPres0D,
                      hTcO2⟩
        -- `tagW ≠ 7`: `vid = lk_v2_ind_is_valid_app(st, w, 0)` and `break`!
        · have hne7 : BitVec.ofNat 32 tagW ≠ 7#32 := fun h => hIsFor (by
            have := congrArg BitVec.toNat h; simp at this; omega)
          have hIndCD : LiveExprIn HD indConst indConstE :=
            liveExprIn_mono_on hPres0D.2 v2Step hIndCR0 hIndC0
          have hIndCRD : HeapReach HD (rcSupp Rkeep) indConst := v2RMono hPres0D.2 hIndCR0
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            refine v2_pos_valid_app_step hValApp hnpLe hniLe hpL htaI hTcO
              hwED (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hwZero]
                simp only [bagSingle, ↓reduceIte]; omega))
              hIndCD (heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hIndCRD)
              hIndNmD (heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hIndNmRD)
              (fun k hk hkl => by
                obtain ⟨pe, hpe0, hpeR0⟩ := hParLive0 k hk hkl
                exact ⟨pe, liveExprIn_mono_on hPres0D.2 v2Step hpeR0 hpe0,
                  heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) (v2RMono hPres0D.2 hpeR0)⟩)
              fun vid taV mV hvid htaV hTcV => ?_
            have hPresV := v2_pos_pres_upd (lh2 := lhI) (ln2 := lnI) (e2 := teW) (ng2 := ngI)
              (ta2 := taV) (by omega) hPres0D
            rcases hvid with rfl | rfl | rfl
            · sym => fsteps; ftactic =>
                exact ⟨lhI, lnI, ngI, teW, taV, HD, extW, tdW, lctxNI, htaV, by omega, hPresV, hTcV⟩
            · sym => fsteps; ftactic =>
                exact ⟨lhI, lnI, ngI, teW, taV, HD, extW, tdW, lctxNI, htaV, by omega, hPresV, hTcV⟩
            · sym => fsteps; ftactic =>
                exact ⟨lhI, lnI, ngI, teW, taV, HD, extW, tdW, lctxNI, htaV, by omega, hPresV, hTcV⟩
          }
  · have hult256 : steps.ult 256#64 = false := by simp [BitVec.ult]; omega
    sym => fsteps; ftactic =>
      exact ⟨lhI, lnI, ngI, teI, taI, HI, extI, tdI, lctxNI, htaI, by omega, hPresI, hTcI⟩
      }

end

#assert_std3 v2_pos_expr_info
#assert_std3 lkV2IndIsValidAppSpec
#assert_std3 lk_v2_ind_is_valid_app_wp
#assert_std3 v2IndPosExtraMem
#assert_std3 v2IndPosPre
#assert_std3 v2IndPosPost
#assert_std3 v2_pos_split_upd
#assert_std3 v2_pos_pres_upd
#assert_std3 v2_pos_pres_trans
#assert_std3 v2_pos_tc_mem_mono
#assert_std3 v2_pos_env_mem_mono
#assert_std3 v2_pos_lctx_mono
#assert_std3 v2_pos_envRecArityOk_mono
#assert_std3 v2_pos_epilogue_step
#assert_std3 v2_pos_inc_step
#assert_std3 v2_pos_dec_extra_step
#assert_std3 v2_pos_mk_local_step
#assert_std3 v2_pos_inst1_step
#assert_std3 v2_pos_whnf_step
#assert_std3 v2_pos_liveName_ne_zero
#assert_std3 v2_pos_forall_body_get
#assert_std3 v2_pos_lctx_live_info
#assert_std3 v2_pos_set_err_pre
#assert_std3 v2_pos_liveExpr_liveObj
#assert_std3 v2_pos_tcPre_rebag
#assert_std3 v2_pos_has_occ_step
#assert_std3 v2_pos_valid_app_step
#assert_std3 lkV2IndCheckPositivitySpec
#assert_std3 lk_v2_ind_check_positivity_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafePos
